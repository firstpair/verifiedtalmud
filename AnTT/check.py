"""Replay one or all AnTT batches with both kernels, writing JSON Lines to stdout."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from tempfile import TemporaryDirectory

if __package__:
    from . import replay
else:
    import replay


def accepted(text, items, kernels=("new", "proved")):
    """Check the kernel identities, item count, omissions and final verdict for one process."""
    if not (re.findall(r"^kernel: (\w+)$", text, re.M) == list(kernels)
            and re.findall(r"^checked: (\d+) items$", text, re.M) == [str(items)]
            and re.findall(r"not checked: (.*?) with the same items;", text, re.M) ==
            ["0 files with statements alone, 0 second files"] * len(kernels)
            and text.rstrip().endswith("\npassed")):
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


@contextmanager
def shared_cache(cache):
    """Give both kernel processes the same read-only files, then check their contents again."""
    def contents():
        entries = {}
        for path in cache.rglob("*"):
            if path.is_symlink() or not (path.is_file() or path.is_dir()):
                raise ValueError(f"Unexpected cache entry: {path}")
            entries[path] = sha256(path.read_bytes()).digest() if path.is_file() else None
        return entries

    original = contents()
    if not any(original.values()):
        raise ValueError("Empty proof cache")
    try:
        for path, digest in original.items():
            path.chmod(0o500 if digest is None else 0o400)
        cache.chmod(0o500)
        yield
        if original != contents():
            raise ValueError("Proof cache changed during kernel replay")
    finally:
        # The cache lives in a fresh temporary directory. Restore access for cleanup.
        cache.chmod(0o700)
        for path in original:
            if path.exists() and not path.is_symlink():
                path.chmod(0o700 if path.is_dir() else 0o600)


def check_kernels(run, cache, common, items, parallel):
    def verify(kernel):
        start = time.monotonic_ns()
        report = run(["antt-core", "--kernel", kernel, *common, "--arena-nodes", "1073741823",
                      "--allow-native-ext", "nat", "--allow-axioms",
                      "Prim.Axiom.ac,Prim.Axiom.lem,ml.Base.Choice.eps", str(cache)])
        end = time.monotonic_ns()
        accepted(report, items, ("new", "proved") if kernel == "both" else (kernel,))
        return start, end

    if parallel:
        with shared_cache(cache), ThreadPoolExecutor(max_workers=2) as pair:
            checks = [pair.submit(verify, kernel) for kernel in ("new", "proved")]
            a, b = (f.result() for f in checks)
            if max(a[0], b[0]) >= min(a[1], b[1]):
                raise ValueError("The kernel calls did not overlap")
    else:
        verify("both")


def check(path, antt_root, memory, parallel=True):
    receipt = expected(path, memory)
    label, limit = receipt["batch"], receipt["limit"]
    common = ["-j", "1", "--memory-limit", limit, "--step-limit", "500000000"]

    def run(cmd):
        result = subprocess.run(cmd, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                env={**os.environ, "ANTT_CACHE_DIR": str(cache)})
        text = result.stdout.decode(errors="replace")
        if result.returncode:
            name = f"{cmd[0]} {cmd[2]}" if cmd[0] == "antt-core" else cmd[0]
            raise ValueError(f"{label} {name} failed ({result.returncode})\n{text[-1500:]}")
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
        check_kernels(run, cache, common, receipt["each"], parallel)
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
    schedule = parser.add_mutually_exclusive_group()
    schedule.add_argument("--parallel-kernels", action="store_true",
                          help="check with new and proved concurrently on the same cache (default)")
    schedule.add_argument("--serial-kernels", metavar="REASON",
                          help="run the two kernels in sequence if the pair does not fit")
    parser.add_argument("--memory-limit", help="override the default per-process limit, e.g. 8GiB")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.compare and (args.parallel_kernels or args.serial_kernels is not None):
        parser.error("--compare reads receipts without running kernels")
    if args.serial_kernels is not None:
        if not args.serial_kernels.strip():
            parser.error("Give a reason for a serial replay")
        print(f"Serial kernel replay requested. {args.serial_kernels}", file=sys.stderr)
    parallel = args.serial_kernels is None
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
        jobs = {pool.submit(check, f, args.antt_root, args.memory_limit, parallel): f
                for f in files}
        for future in as_completed(jobs):
            try:
                print(json.dumps(future.result(), sort_keys=True), flush=True)
            except (OSError, subprocess.SubprocessError, ValueError, SystemExit) as error:
                print(jobs[future].name, error, file=sys.stderr, flush=True)
                failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
