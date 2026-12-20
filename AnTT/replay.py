"""Look up a theorem, extract its checked batch or audit the entire distribution."""
import argparse
import collections
import functools
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent


def read(name):
    return json.loads((root / name).read_text(encoding="utf8"))


def require(condition, message):
    if not condition:
        raise SystemExit(f"Audit failed at {message}")


def safe(name):
    path = Path(name)
    require(not path.is_absolute() and ".." not in path.parts, name)
    return path


@functools.lru_cache(maxsize=2)
def unpack(pack):
    return subprocess.check_output(["zstd", "-qdc", root / safe(pack)])


def source(name, digest):
    if name in variants:
        pack, start, size = variants[name]
        data = unpack(pack)[start:start + size]
    else:
        data = (root / safe(name)).read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, name)
    return data


def source_links():
    """Find the checked declaration of each registered theorem in the public source tree."""
    modules = collections.defaultdict(dict)
    for theorem, (_, name, symbol, _) in index.items():
        require(name.startswith("sources/src/") and symbol not in modules[name], theorem)
        modules[name][symbol] = theorem
    links = {}
    for name, symbols in modules.items():
        with (root / safe(name)).open(encoding="utf8") as src:
            for number, line in enumerate(src, 1):
                if line.startswith(("pub ", "abbrev pub ")):
                    parts = line.removeprefix("abbrev ").split(maxsplit=2)
                    if len(parts) == 3 and parts[1] in symbols and parts[2].startswith(":"):
                        theorem = symbols[parts[1]]
                        require(theorem not in links, theorem)
                        links[theorem] = f"AnTT/{name}#L{number}"
    require(links.keys() == index.keys(), "source links")
    return links


def audit():
    for name, digest in read("inputs.json").items():
        data = (root.parent / safe(name)).read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, name)
    hashes = {}
    seen = set()
    batches = list((root / "batches").glob("*.json"))
    for path in batches:
        batch = read(path)
        require(batch["verdict"].startswith("PASSED:"), path)
        for name, digest in batch["files"].values():
            require(hashes.setdefault(name, digest) == digest, name)
        locations = {entry[0] for entry in batch["files"].values()}
        for name in batch["targets"]:
            label, loc, symbol, _ = index[name]
            require(label == path.stem and loc in locations and symbol and name not in seen, name)
            seen.add(name)
    summary = read("summary.json")
    require(len(batches) == summary["batches"], "batch count")
    require(seen == set(index) and len(seen) == summary["verified"], "coverage")
    require(collections.Counter(row[3] for row in index.values()) == summary["axioms"], "axioms")
    require(set(variants) <= hashes.keys(), "variants")
    for name in sorted(hashes, key=lambda n: variants.get(n, [""])[0]):
        source(name, hashes[name])
    print(f"Matched {len(seen):,} targets in {len(batches):,} batches and {len(hashes):,} source files.")


def extract(batch, dest, antt):
    dest.mkdir(parents=True, exist_ok=False)
    project = batch["project"]
    if antt:
        lib = antt.resolve() / "lib"
        project["mounts"] = {"std": str(lib), "native": str(lib / "native")}
    (dest / "antt-project.json").write_text(json.dumps(project, indent=2))
    for rel, (name, digest) in batch["files"].items():
        path = dest / safe(rel)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source(name, digest))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("theorem", nargs="?")
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--links", type=Path, help="write a new JSON file of repository-relative source links")
    parser.add_argument("--extract", type=Path)
    parser.add_argument("--antt-root", type=Path)
    args = parser.parse_args()
    index = read("theorems.json")
    variants = read("packs.json")
    if args.audit or args.links:
        links = source_links()
    if args.audit:
        audit()
    if args.links:
        with args.links.open("x", encoding="utf8") as out:
            json.dump(links, out, sort_keys=True, ensure_ascii=False, indent=1)
            out.write("\n")
    if args.theorem:
        if args.theorem not in index:
            parser.error("Use an exact Lean name from theorems.json")
        label, path, symbol, axioms = index[args.theorem]
        batch = read(safe(f"batches/{label}.json"))
        print(label, path, symbol, axioms, batch["verdict"], sep="\n")
        if args.extract:
            extract(batch, args.extract, args.antt_root)
    elif not (args.audit or args.links) or args.extract:
        parser.error("Provide a theorem name, --audit or --links")
