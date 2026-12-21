#!/usr/bin/env python3
"""Map archived public declarations to their quoted input lines for reader links."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
import gzip
from io import BytesIO
import json
from pathlib import Path
import sys

import collection as c

READING = Path(__file__).resolve().parents[1]
ROOT = READING.parent


def declarations(data):
    for line, text in enumerate(data.decode("utf-8").split("\n"), 1):
        if text.startswith(("pub ", "abbrev pub ")) and (match := c.PUBLIC.match(text)):
            yield line, match[1]


def locate(item):
    name, (original, editable, _) = item
    src = (ROOT / c.safe(name)).read_bytes()
    other = (READING / c.safe(name + ".in")).read_bytes()
    c.require(c.sha(src) == original and c.sha(other) == editable, f"Digest mismatch at {name}")
    pairs = {}
    for before, after in zip(declarations(src), declarations(other), strict=True):
        c.require(before[1] == after[1], f"Different declaration at {name} line {before[0]}")
        pairs[str(before[0])] = after[0]
    return "AnTT/" + name, pairs, len(other) > 950_000


def line_map(jobs):
    table = c.digests(READING)
    groups = sorted(table.items())
    with ProcessPoolExecutor(jobs) if jobs > 1 else nullcontext() as pool:
        results = pool.map(locate, groups, chunksize=32) if pool else map(locate, groups)
        files, large = {}, []
        for key, lines, big in results:
            if lines:
                files[key] = lines
                if big:
                    large.append(key)
    info = c.read(READING / "run.json")
    return {"edition": "readable-antt-1", "inputs": info["digests_sha256"],
            "index": info["index_sha256"], "large": large, "files": files}


def compressed(data):
    out = BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0) as f:
        f.write(json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
    return out.getvalue()


def shards(data):
    """Fetch only the part for the module in view, usually a few kilobytes."""
    buckets = [{**data, "files": {}, "large": []} for _ in range(64)]
    for name, lines in data["files"].items():
        number = 0
        for char in name:
            number = (31 * number + ord(char)) % 64
        target = buckets[number]
        target["files"][name] = lines
        if name in data["large"]:
            target["large"].append(name)
    for i, bucket in enumerate(buckets):
        yield f"{i}.json.gz", bucket


def publish(path, data, check):
    if check:
        with gzip.open(path, "rt", encoding="utf-8") as src:
            c.require(json.load(src) == data, f"Different lines in {path}")
    else:
        payload = compressed(data)
        with path.open("xb") as out:
            out.write(payload)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", type=Path, help="a new .json.gz file or the one to check")
    p.add_argument("--shards", action="store_true", help="use a directory of 64 small maps for the website")
    p.add_argument("--check", action="store_true", help="verify every entry in a saved map")
    p.add_argument("-j", type=int, default=4, help="number of concurrent file readers")
    args = p.parse_args()
    if not 1 <= args.j <= 256 or (not args.shards and not args.file.name.endswith(".json.gz")):
        p.error("Choose a .json.gz path and 1 to 256 workers")
    try:
        data = line_map(args.j)
        count = sum(map(len, data["files"].values()))
        c.require(count, "Empty map")
        if args.shards:
            if not args.check:
                args.file.mkdir()
            for name, part in shards(data):
                publish(args.file / name, part, args.check)
        else:
            publish(args.file, data, args.check)
        print(f"Matched {count:,} public declarations in {len(data['files']):,} files at {args.file}.")
    except (OSError, TypeError, ValueError, KeyError) as exc:
        sys.exit(f"Line map failed. {exc}")


if __name__ == "__main__":
    main()
