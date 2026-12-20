"""Replay one or all AnTT batches with both kernels, writing JSON Lines to stdout."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import replay
else:
    import replay


def accepted(text, items):
    """Require both kernel reports including their omission counts."""
    if not (re.findall(r"^kernel: (\w+)$", text, re.M) == ["new", "proved"]
            and re.findall(r"^checked: (\d+) items$", text, re.M) == [str(items)]
            and re.findall(r"not checked: (.*?) with the same items;", text, re.M) ==
            ["0 files with statements alone, 0 second files"] * 2
            and text.rstrip().endswith("passed")):
        raise ValueError("Incomplete kernel replay\n" + text[:750] + "\n" + text[-250:])


def expected(path, memory):
    batch = replay.read(path)
    label = "context" if path.name == "manifest.json" else path.stem
    verdict = re.fullmatch(r"PASSED: (\d+) of (\d+) declarations; each kernel checked (\d+) items",
                           batch["verdict"])
    if not verdict or verdict[1] != verdict[2]:
        raise ValueError(f"Unexpected recorded verdict for {label}")
    limit = memory or ("4GiB" if label.endswith("Gehenna-lemmas") else "8GiB")
    return dict(batch=label, sha256=sha256(path.read_bytes()).hexdigest(), count=len(batch["targets"]),
                limit=limit, each=int(verdict[3]), both="passed")


def compare(files, receipts, memory):
    """Match records by manifest name. This compares results, without running a kernel."""
    wanted = {p.stem if p.name != "manifest.json" else "context": expected(p, memory)
              for p in files}
    if len(wanted) != len(files):
        raise ValueError("Clashing batch names")
    for line in receipts:
        row = json.loads(line)
        name = row["batch"]
        if wanted.pop(name, None) != row:
            raise ValueError(f"Unknown, repeated or different batch result: {name}")
    if wanted:
        raise ValueError(f"Missing results for {len(wanted)} batches")


def check(path, antt_root, memory):
    receipt = expected(path, memory)
    label, limit = receipt["batch"], receipt["limit"]
    common = ["-j", "1", "--memory-limit", limit, "--step-limit", "500000000"]

    def run(cmd):
        result = subprocess.run(cmd, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                env={**os.environ, "ANTT_CACHE_DIR": str(cache)})
        text = result.stdout.decode(errors="replace")
        if result.returncode:
            raise ValueError(f"{label} {cmd[0]} failed ({result.returncode})\n{text[-1500:]}")
        return text

    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve() / "proof"
        replay.extract(replay.read(path), root, antt_root)
        cache = root / "cache"
        cache.mkdir()
        report = run(["antt", "check", *common, "src"])
        if ("1 library checked together:" not in report
                or re.search(r"\b[1-9]\d* (?:rejected|with holes|not\b)", report)):
            raise ValueError(f"Incomplete elaboration of {label}\n{report[-1000:]}")
        report = run(["antt-core", "--kernel", "both", *common, "--arena-nodes", "1073741823",
                      "--allow-native-ext", "nat", "--allow-axioms",
                      "Prim.Axiom.ac,Prim.Axiom.lem,ml.Base.Choice.eps", str(cache)])
        accepted(report, receipt["each"])
        if sha256(path.read_bytes()).hexdigest() != receipt["sha256"]:
            raise ValueError(f"Batch changed during replay: {label}")
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("theorem", nargs="?", help="exact registered Lean name")
    choice.add_argument("--context", action="store_true", help="only the supplementary checks")
    choice.add_argument("--all", action="store_true", help="all batches including supplementary checks")
    choice.add_argument("--compare", type=Path, metavar="FILE",
                        help="compare a full JSON Lines report with the manifests, without running kernels")
    parser.add_argument("--antt-root", type=Path, help="AnTT directory containing lib (default /opt/antt)")
    parser.add_argument("--jobs", type=int, default=1, help="number of concurrent batches")
    parser.add_argument("--memory-limit", help="override the default per-process limit, e.g. 8GiB")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    base = replay.root / "batches"
    context = replay.root / "context/manifest.json"
    replay.variants = replay.read("packs.json")
    if args.context:
        files = [context]
    elif args.theorem:
        index = replay.read("theorems.json")
        if args.theorem not in index:
            parser.error("Use an exact Lean name from theorems.json")
        files = [base / replay.safe(index[args.theorem][0] + ".json")]
    else:
        files = sorted(base.glob("*.json"))
        if len(files) != replay.read("summary.json")["batches"]:
            raise ValueError("Incomplete batch directory")
        files.append(context)
    if args.compare:
        with args.compare.open(encoding="utf8") as results:
            compare(files, results, args.memory_limit)
        print(f"Matched all {len(files) - 1:,} registered batches and the supplementary checks.")
        return 0
    failed = False
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs = {pool.submit(check, f, args.antt_root, args.memory_limit): f for f in files}
        for future in as_completed(jobs):
            try:
                print(json.dumps(future.result(), sort_keys=True), flush=True)
            except (OSError, subprocess.SubprocessError, ValueError, SystemExit) as error:
                print(jobs[future].name, error, file=sys.stderr, flush=True)
                failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
