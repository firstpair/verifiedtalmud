#!/usr/bin/env python3
"""Open a stock project by Lean name and optionally check it with both kernels."""
import argparse
import json
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "tools"))
from collection import PUBLIC, read, receipts, require, safe, source_digest, theorems, verify_pair
from quote_project import AXIOMS, EXTENSIONS, check


def project(label, report, seen=None):
    require(safe(label).name == label, "Bad batch name")
    path = ROOT / "proofs" / label
    require(not path.is_symlink() and path.is_dir(), f"Missing project {label}")
    config = read(path / "antt-project.json")
    verify_pair(label, report)
    require(config == {"name": "ml", "axioms": AXIOMS,
                       "mounts": {"std": "/opt/antt/lib", "native": "/opt/antt/lib/native"},
                       "native-extensions": EXTENSIONS if report["changed"] else ["nat"]},
            f"Unexpected project settings for {label}")
    require(config["native-extensions"] == report["extensions"], f"Extensions differ for {label}")
    require(source_digest(path, seen) == report["source_sha256"], f"Changed stock source in {label}")
    return path, config


def audit_names(names, records):
    """Confirm every index entry still locates exactly one stock declaration."""
    files, counts = {}, {}
    for name, (label, source, symbol, _) in names.items():
        require(label in records and source.startswith("sources/src/"), name)
        path = ROOT / "proofs" / label / safe(source.removeprefix("sources/"))
        symbols = files.setdefault(path, {})
        require(symbol not in symbols, f"Repeated symbol at {name}")
        symbols[symbol] = 0
        counts[label] = counts.get(label, 0) + 1
    require(counts == {k: r["targets"] for k, r in records.items() if k != "context"},
            "Index and batch totals differ")
    for path, expected in files.items():
        with path.open(encoding="utf-8") as f:
            for line in f:
                m = PUBLIC.match(line)
                if m and m[1] in expected:
                    expected[m[1]] += 1
        require(set(expected.values()) == {1}, f"Missing or repeated declaration in {path}")
    print(f"Located {len(names):,} stock declarations.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    choice = p.add_mutually_exclusive_group(required=True)
    choice.add_argument("theorem", nargs="?", help="exact name from theorems.json")
    choice.add_argument("--batch", help="a batch in proofs/")
    choice.add_argument("--audit", action="store_true", help="check every source digest without running kernels")
    p.add_argument("--check", action="store_true", help="run a fresh check on the selected batch")
    p.add_argument("--antt-root", type=Path, default=Path("/opt/antt"), help="stock checkout containing lib")
    p.add_argument("-j", "--jobs", type=int, default=2, help="front-end threads")
    p.add_argument("--workers", type=int, help="threads per kernel, default half the front-end count")
    args = p.parse_args()
    if args.audit and args.check:
        p.error("Select a theorem or batch with --check")
    if args.workers is None:
        args.workers = max(1, args.jobs // 2)
    if not 1 <= args.jobs <= 256 or not 1 <= args.workers <= 256:
        p.error("Use between 1 and 256 workers")
    try:
        records = receipts(ROOT)
        info = read(ROOT / "run.json")
        require(info["complete"] is True and sum(row["each"] for row in records.values()) ==
                info["items_per_kernel"], "Incomplete collection or different kernel totals")
        require(sum(row["targets"] for key, row in records.items() if key != "context") ==
                info["theorems"] and records.get("context", {}).get("targets", 0) ==
                info["supplementary_checks"], "Different theorem counts")
        if args.audit:
            seen = {}
            require({x.name for x in (ROOT / "proofs").iterdir()} == records.keys(), "Project list differs")
            for label, report in records.items():
                project(label, report, seen)
            audit_names(theorems(ROOT, ROOT), records)
            print(f"Matched all {len(records):,} stock project digests. No proofs were run.")
            return
        if args.theorem:
            row = theorems(ROOT, ROOT).get(args.theorem)
            require(row, "Use the exact Lean name from theorems.json")
            label, source, symbol, _ = row
        else:
            label = args.batch
        report = records[label]
        path, config = project(label, report)
        print(f"{label} · {report['targets']} targets · {report['each']} items per kernel", file=sys.stderr)
        if args.theorem:
            file = path / safe(source.removeprefix("sources/"))
            found = []
            with file.open(encoding="utf-8") as stream:
                pattern = re.compile(r"^(?:abbrev )?pub " + re.escape(symbol) + r"[ \t]*:")
                for line, text in enumerate(stream, 1):
                    if pattern.match(text):
                        found.append(line)
            require(len(found) == 1, f"Could not locate {args.theorem}")
            print(f"{file.relative_to(ROOT)}:{found[0]} · {symbol}")
        else:
            print(path.relative_to(ROOT))
        if args.check:
            lib = args.antt_root.resolve() / "lib"
            require((lib / "native").is_dir(), "Use --antt-root to point to the AnTT checkout")
            with TemporaryDirectory(prefix="stock-") as temp:
                out = Path(temp)
                shutil.copytree(path / "src", out / "src")
                config["mounts"] = {"std": str(lib), "native": str(lib / "native")}
                (out / "antt-project.json").write_text(json.dumps(config), encoding="utf-8")
                pair = check(out, args.jobs, args.workers, report["limit"], report["each"])
                print(json.dumps({"batch": label, **pair}, sort_keys=True))
    except (OSError, KeyError, TypeError, ValueError) as exc:
        p.exit(1, f"Stock project failed. {exc}\n")


if __name__ == "__main__":
    main()
