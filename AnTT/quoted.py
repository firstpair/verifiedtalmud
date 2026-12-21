#!/usr/bin/env python3
"""Find a readable declaration or reconstruct and check its complete stock AnTT batch."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
READING = ROOT / "reading"
TOOLS = READING / "tools"
sys.path.insert(0, str(TOOLS))
import lean_strings
import quote_project
import collection
import replay


def require(ok, why):
    if not ok:
        raise ValueError(why)


def find_declaration(source, name):
    """The bridge separates top-level declarations with blank lines."""
    pattern = r"^(?:abbrev )?pub " + re.escape(name) + r"[ \t]*:"
    matches = list(re.finditer(pattern, source, re.MULTILINE))
    require(len(matches) == 1, f"Expected exactly one declaration of {name}")
    start = matches[0].start()
    stop = source.find("\n\n", start)
    block = source[start:stop if stop != -1 else len(source)].rstrip("\n")
    return source.count("\n", 0, start) + 1, block


def display(name, row, batch, spelling, table):
    label, path, symbol, axioms = row
    matches = [(rel, digest) for rel, (src, digest) in batch["files"].items() if src == path]
    require(len(matches) == 1 and name in batch["targets"], f"{name} is missing from {label}")
    rel, digest = matches[0]
    mirror = None if spelling == "original" else collection.mirror(READING, table, path, digest)
    if mirror is None:
        source, location = replay.source(path, digest).decode("utf-8"), "AnTT/" + path
    else:
        source, location = mirror.read_text(encoding="utf-8"), "AnTT/reading/" + path + ".in"
        if spelling == "stock":
            source = lean_strings.stock_file(source)
            require(collection.sha(source.encode("utf-8")) == table[path][2], f"Unexpected stock source for {name}")
    if spelling == "stock":
        location = label + "/" + rel
    line, text = find_declaration(source, symbol)
    print(f"{name} · {spelling} · {location}#L{line}", file=sys.stderr)
    print(f"Original batch {label} · reported axioms {axioms or 'none'}", file=sys.stderr)
    print(text)


def single(args, label, row):
    path = collection.manifest(ROOT, label)
    batch, receipt = collection.load_batch(path, label, collection.receipts(READING)[label])
    table = collection.digests(READING)
    if row:
        display(args.theorem, row, batch, args.spelling, table)
    else:
        print(f"{label} · {len(batch['targets'])} target names", file=sys.stderr)
    if not (args.extract or args.check):
        return
    with TemporaryDirectory(prefix="quoted-") as tmp:
        source = Path(tmp) / "archive"
        out = args.extract or (Path(tmp) / "stock")
        replay.extract(batch, source, args.antt_root)
        edits = args.edits
        if not edits:
            # Reuse checked primary inputs. Packed variants are regenerated from
            # the exact archived version, even when the logical path is shared.
            for rel, (name, checksum) in batch["files"].items():
                if name not in table:
                    continue
                mirror = collection.mirror(READING, table, name, checksum)
                edits = Path(tmp) / "inputs"
                staged = edits / replay.safe(rel + ".in")
                staged.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(mirror, staged)
        counts = quote_project.convert(source, out, edits, args.jobs)
        digest = collection.source_digest(out)
        expected = None
        if args.edits:
            print("Edited project. The published receipt applies only to the original input.", file=sys.stderr)
        else:
            require(receipt["source_sha256"] == digest, f"Different generated project for {label}")
            require(receipt["changed"] == counts.get("changed", 0), f"Different module count for {label}")
            expected = receipt["each"]
        print(f"{label} · stock source SHA-256 {digest}", file=sys.stderr)
        if args.extract:
            print(f"Wrote {out.resolve()}", file=sys.stderr)
        if args.check:
            pair = quote_project.check(out, args.jobs, args.workers, receipt["limit"], expected)
            print(json.dumps({"batch": label, "source_sha256": digest, **pair}, sort_keys=True), file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choose = parser.add_mutually_exclusive_group(required=True)
    choose.add_argument("theorem", nargs="?", help="exact Lean name from AnTT/theorems.json")
    choose.add_argument("--batch", help="one batch label, including context where available")
    choose.add_argument("--audit", action="store_true", help="regenerate all distinct source versions and verify receipts")
    choose.add_argument("--links", type=Path, help="write a new JSON file of reading paths and line numbers")
    choose.add_argument("--inventory", action="store_true", help="check coverage, manifests and paired reports")
    parser.add_argument("--spelling", choices=("reading", "stock", "original"), default="reading")
    parser.add_argument("--extract", type=Path, help="write the whole stock project to a fresh directory")
    parser.add_argument("--edits", type=Path, help="the edited reading/ folder of a previously extracted batch")
    parser.add_argument("--bundle", type=Path, help="with --audit, export a new .tar.zst of all stock projects")
    parser.add_argument("--check", action="store_true", help="run the stock front end and both kernels on Linux")
    parser.add_argument("--antt-root", type=Path, help="AnTT checkout containing lib, default /opt/antt")
    parser.add_argument("-j", "--jobs", type=int, default=1, help="layout and elaboration workers")
    parser.add_argument("--workers", type=int, help="threads per kernel, default half of -j with a minimum of one")
    parser.add_argument("--batches", type=int, default=1, help="simultaneous batches in --audit --check")
    args = parser.parse_args()
    if args.workers is None:
        args.workers = max(1, args.jobs // 2)
    if not all(1 <= n <= 256 for n in (args.workers, args.jobs, args.batches)):
        parser.error("Worker counts must lie between 1 and 256")
    if args.bundle and (not args.audit or args.check):
        parser.error("--bundle requires --audit without --check")
    if args.edits and not args.extract:
        parser.error("--edits requires --extract and a new output path")
    if (args.inventory or args.links) and args.check:
        parser.error("Use a theorem, --batch or --audit with --check")
    if (args.audit or args.inventory or args.links) and args.extract:
        parser.error("--extract requires one theorem or batch")
    if args.batches > 1 and not (args.audit and args.check):
        parser.error("--batches is for --audit --check")
    if not args.theorem and args.spelling != "reading":
        parser.error("--spelling requires a theorem")
    try:
        replay.variants = replay.read("packs.json")
        if args.audit or args.inventory:
            collection.audit(ROOT, args)
        elif args.links:
            collection.links(ROOT, args.links)
        elif args.batch:
            single(args, args.batch, None)
        else:
            row = collection.theorems(ROOT, READING).get(args.theorem)
            require(row, "Use an exact Lean name from AnTT/theorems.json")
            single(args, row[0], row)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Reading failed. {exc}\n")


if __name__ == "__main__":
    main()
