"""Reconstruct and check the readable edition from the immutable AnTT release."""
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed
from contextlib import nullcontext
from functools import partial
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import stat
import sys
from tempfile import TemporaryDirectory

import lean_strings
import quote_project

HASH = re.compile(r"[0-9a-f]{64}")
VERDICT = re.compile(r"PASSED: (\d+) of \1 declarations; each kernel checked (\d+) items")
PUBLIC = re.compile(r"^(?:abbrev )?pub (\S+) *:")


def require(test, msg):
    if not test:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def safe(name):
    path = Path(name)
    require(path.parts and name == path.as_posix() and not path.is_absolute()
            and ".." not in path.parts and "\\" not in name and "\0" not in name, f"Unsafe path {name!r}")
    return path


def source_key(hashes):
    """Bind every relative file name to its bytes, independent of library mount points."""
    encoded = json.dumps(sorted(hashes.items()), separators=(",", ":")).encode()
    return sha(encoded)


def source_digest(folder, seen=None):
    """Verify all source bytes. An extracted download may have many hard links."""
    src = folder / "src"
    require(src.is_dir() and not src.is_symlink(), f"Expected a source directory in {folder}")
    checks = {}
    queue = [src]
    while queue:
        with os.scandir(queue.pop()) as entries:
            for entry in entries:
                path = Path(entry.path)
                if entry.is_dir(follow_symlinks=False):
                    queue.append(path)
                    continue
                info = entry.stat(follow_symlinks=False)
                require(stat.S_ISREG(info.st_mode) and path.suffix == ".antt", f"Unexpected input {path}")
                key = (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)
                if seen is None or not info.st_ino or info.st_nlink < 2:
                    value = digest(path)
                else:
                    if key not in seen:
                        seen[key] = digest(path)
                    value = seen[key]
                checks[path.relative_to(folder).as_posix()] = value
    require("src/Lib.antt" in checks, f"Missing Lib.antt in {folder}")
    return source_key(checks)


def theorems(root, reading):
    data = (root / "theorems.json").read_bytes()
    require(sha(data) == read(reading / "run.json")["index_sha256"], "The theorem index changed")
    return json.loads(data)


def manifest(root, label):
    require(label and safe(label).name == label and label != ".", "Bad batch label")
    if label == "context":
        return root / "context/manifest.json"
    return root / "batches" / (label + ".json")


def receipts(reading):
    info = read(reading / "run.json")
    for tool in ("lean_strings", "kernel_pair", "quote_project"):
        require(info["tools"][tool] == digest(reading / "tools" / (tool + ".py")),
                f"Different bridge tool {tool}")
    for tool in ("antt", "antt-core"):
        require(HASH.fullmatch(info["tools"][tool]), tool)
    layouts = info["layout_versions"]
    require(layouts.get(info["tools"]["lean_strings"]) == info["bridge"]
            and all(HASH.fullmatch(k) and re.fullmatch("[0-9a-f]{40}", v) for k, v in layouts.items()),
            "Unknown layout revision")
    records = reading / "checks.jsonl"
    require(info["reports_sha256"] == digest(records), "The paired reports changed")
    rows = {}
    with records.open(encoding="utf-8") as r:
        for line in r:
            row = json.loads(line)
            key = row["batch"]
            require(key not in rows, f"Repeated batch {key}")
            require(row.get("layout_sha256") in layouts, f"{key} layout tool")
            rows[key] = row
    require(len(rows) == info["batches"], "Missing reports")
    return rows


def digests(reading):
    """A fast lookup never reparses every declaration in the surrounding module."""
    table = reading / "digests.tsv"
    info = read(reading / "run.json")
    require(digest(table) == info["digests_sha256"], "Editable source table changed")
    result = {}
    with table.open(encoding="utf-8") as f:
        require(next(f, "").rstrip("\n") == "source\toriginal_sha256\teditable_sha256\tstock_sha256",
                "Bad source table header")
        for line in f:
            name, raw, edit, stock = line.rstrip("\n").split("\t")
            require(name not in result and safe(name).parts[:2] in (("sources", "src"), ("context", "src"))
                    and name.endswith(".antt")
                    and all(HASH.fullmatch(h) for h in (raw, edit, stock)), name)
            result[name] = raw, edit, stock
    require(len(result) == info["editable_modules"], "Incomplete source table")
    return result


def mirror(reading, table, name, checksum):
    path = reading / safe(name + ".in")
    require(not path.is_symlink() and path.resolve().is_relative_to(reading.resolve()), f"Unexpected link {path}")
    if name not in table:
        require(not path.exists(), f"Unexpected editable input {name}")
        return None
    raw, edit, _ = table[name]
    require(checksum == raw and digest(path) == edit, f"Changed input {name}")
    return path


def verify_pair(label, row):
    require(label == row["batch"] and safe(label).name == label, f"Unexpected batch {label}")
    for key in ("source_sha256", "cache_sha256"):
        require(HASH.fullmatch(row[key]), f"{label} {key}")
    for key in ("workers", "elab_workers"):
        require(type(row[key]) is int and row[key] > 0, f"{label} {key}")
    for key in ("each", "targets"):
        require(type(row[key]) is int and row[key] > 0, f"{label} {key}")
    pair = row["kernels"]
    require(row["parallel"] is True and pair.keys() == {"new", "proved"}, f"{label} kernels")
    a, b = pair.values()
    require(a["items"] == b["items"] == row["each"] and a["modules"] == b["modules"] > 0,
            f"{label} kernel counts")
    for k in (a, b):
        times = (row["started"], row["elaborated"], k["start"], k["end"], row["finished"])
        require(all(type(v) in (float, int) and math.isfinite(v) and v > 0 for v in times) and sorted(times) == list(times),
                f"{label} invalid time")
    require(max(a["start"], b["start"]) < min(a["end"], b["end"]), f"{label} serial kernel calls")


def load_batch(path, label, row):
    raw = path.read_bytes()
    data = json.loads(raw)
    require(row["batch"] == label and row["manifest_sha256"] == sha(raw), f"{label} manifest")
    project = data["project"]
    require(project["name"] == "ml" and project["axioms"] == quote_project.AXIOMS and
            project["native-extensions"] == ["nat"], f"{label} original policy")
    changes = row["changed"]
    require(type(changes) is int and 0 <= changes <= len(data["files"]), f"{label} changes")
    expected = VERDICT.fullmatch(data["verdict"])
    require(expected and int(expected[2]) + (6 if changes else 0) == row["each"], f"{label} items")
    require(row["extensions"] == (quote_project.EXTENSIONS if changes else ["nat"]), f"{label} extensions")
    default = "4GiB" if label.endswith("Gehenna-lemmas") else "8GiB"
    require(row["limit"] == data.get("task_memory", default), f"{label} memory limit")
    require(row["targets"] == len(data["targets"]) == len(set(data["targets"])), f"{label} targets")
    verify_pair(label, row)
    return data, row


def inventory(root):
    reading = root / "reading"
    reports = receipts(reading)
    names = theorems(root, reading)
    release = read(root / "summary.json")
    labels = {f.stem for f in (root / "batches").glob("*.json")}
    require(len(labels) == release["batches"] and len(names) == release["verified"], "Release totals")
    if (root / "context/manifest.json").is_file():
        labels.add("context")
    require(reports.keys() == labels, "Different manifest and report sets")
    targets, files = set(), {}
    for label in sorted(labels):
        doc, row = load_batch(manifest(root, label), label, reports[label])
        if label != "context":
            require(targets.isdisjoint(doc["targets"]), f"{label} repeats a target")
            targets.update(doc["targets"])
            sources = {name for name, _ in doc["files"].values()}
            for n in doc["targets"]:
                require(names[n][0] == label and names[n][1] in sources, f"{n} index")
        else:
            require(set(doc["targets"]) == {v["target"] for v in doc["checks"].values()}, "Supplementary checks")
        for rel, (name, checksum) in doc["files"].items():
            require(safe(rel).parts[0] == "src" and rel.endswith(".antt") and
                    safe(name).parts[0] in {"sources", "variants", "context"}, f"{label} {rel}")
            require(HASH.fullmatch(checksum) and files.setdefault(name, checksum) == checksum, name)
    require(names.keys() == targets, "Missing theorem names")
    info = read(reading / "run.json")
    require(info["complete"] is True and info["supplementary_checks"] ==
            reports.get("context", {}).get("targets", 0), "Supplementary target count")
    require(len(names) == info["theorems"] and sum(r["each"] for r in reports.values()) ==
            info["items_per_kernel"] and len(set(files.values())) == info["distinct_modules"], "Replay totals")
    table = digests(reading)
    require(sum(row[1] in table for row in names.values()) == info["theorems_in_edited_modules"],
            "Wrong number of theorems in editable modules")
    for name, (original, _, _) in table.items():
        require(files.get(name) == original, f"Wrong original for {name}")
    return reports, files


def links(root, output):
    """Find reading locations independently. An archived line number may have moved."""
    reading = root / "reading"
    expected = theorems(root, reading)
    table = digests(reading)
    grouped = defaultdict(dict)
    for name, (_, path, symbol, _) in expected.items():
        require(symbol not in grouped[path], name)
        grouped[path][symbol] = name
    result = {}
    for path, names in sorted(grouped.items()):
        source = root / safe(path)
        if path in table:
            source = mirror(reading, table, path, table[path][0])
        rel = "AnTT/" + source.relative_to(root).as_posix()
        with source.open(encoding="utf-8") as f:
            for line, text in enumerate(f, 1):
                m = PUBLIC.match(text)
                if m and m[1] in names:
                    key = names[m[1]]
                    require(key not in result, f"Repeated declaration {key}")
                    result[key] = [rel, line, m[1]]
    require(result.keys() == expected.keys(), f"Located only {len(result)} of {len(expected)} names")
    with output.open("x", encoding="utf-8") as out:
        json.dump(result, out, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        out.write("\n")
    print(f"Located {len(result):,} declarations in {output}")


def tasks(files, packs):
    """One conversion per distinct input. Read each packed set of variants once."""
    require(packs.keys() == {p for p in files if p.startswith("variants/")}, "Packed files differ")
    seen, groups, uncompressed = set(), defaultdict(list), []
    for path, key in sorted(files.items(), key=lambda item: item[0] in packs):
        # All primary files must be compared with their on-disk editable copies.
        if path in packs:
            pack, start, size = packs[path]
            groups[pack].append((path, key, start, size, key not in seen))
        else:
            uncompressed.append((path, key, 0, 0, True))
        seen.add(key)
    yield from groups.items()
    for i in range(0, len(uncompressed), 64):
        yield None, uncompressed[i:i + 64]


# An independent decoder for the literal syntax in these two releases.
# Compare Unicode code points in file order, including every combining mark.
QUOTES = re.compile(r'"(?:[^"\\\n]|\\.)*"')
ESCAPE = re.compile(r"\\(?:u\{[0-9a-fA-F]{1,6}\}|x[0-7][0-9a-fA-F]|.)")
SHORT = {'"': '"', "'": "'", "\\": "\\", "n": "\n", "r": "\r", "t": "\t", "0": "\0"}
DIRECTIONAL = re.compile("[\u061c\u200e\u200f\u202a-\u202e\u2066-\u2069]")


def unescape(match):
    text = match[0]
    if text[1] in ("u", "x"):
        value = int(text[3:-1] if text[1] == "u" else text[2:], 16)
        require(value <= 0x10FFFF and not 0xD800 <= value <= 0xDFFF, "Expected a Unicode scalar")
        return chr(value)
    require(text[1] in SHORT, f"Invalid escape {text}")
    return SHORT[text[1]]


def literal_texts(source):
    for token in QUOTES.finditer(source):
        body = token[0][1:-1]
        yield ESCAPE.sub(unescape, body) if "\\" in body else body


HEBREW = re.compile("[א-ת]")
# Hebrew combining marks. Exclude punctuation such as maqaf and sof pasuq.
POINT = re.compile("[\u0591-\u05bd\u05bf\u05c1\u05c2\u05c4\u05c5\u05c7]")


def compare_literals(name, editable, emitted):
    """Compare ordered Unicode values and count each literal once per version."""
    require(not DIRECTIONAL.search(editable) and not DIRECTIONAL.search(emitted),
            f"Unescaped direction control in {name}")
    require(not re.search(r"[\u0590-\u08ff]", emitted), f"Unescaped RTL text in stock {name}")
    count = scalars = hebrew = pointed = 0
    for index, (left, right) in enumerate(zip(literal_texts(editable), literal_texts(emitted), strict=True), 1):
        if left != right:
            raise ValueError(f"Literal {index} differs in {name}")
        count += 1
        scalars += len(left)
        hebrew += bool(HEBREW.search(left))
        pointed += bool(POINT.search(left))
    return dict(strings=count, scalars=scalars, hebrew=hebrew, pointed=pointed)


def process(task, *, root, cache):
    pack, rows = task
    stream = subprocess.check_output(["zstd", "-qdc", root / safe(pack)]) if pack else None
    answers = []
    for name, key, offset, size, convert in rows:
        raw = stream[offset:offset + size] if pack else (root / safe(name)).read_bytes()
        require(sha(raw) == key, f"Archive changed at {name}")
        if not convert:
            continue
        source = raw.decode("utf-8")
        code, editable, _ = quote_project.layout(source)
        counts = {}
        if editable is not None:
            import compare_terms
            counts = compare_literals(name, editable, code)
            counts["modules"] = 1
            counts["clauses"] = compare_terms.compare(source, editable, name)
        if editable is not None and not pack:
            mirror = root / "reading" / safe(name + ".in")
            require(not mirror.is_symlink() and mirror.read_bytes() == editable.encode("utf-8"),
                    f"Changed reading at {name}")
        emitted = code.encode("utf-8")
        stock = sha(emitted)
        if cache:
            # Each digest has its own path. A shared primary module may occur
            # both in the main corpus and in a supplementary word-list check.
            path = cache / key[:2] / key
            path.parent.mkdir(exist_ok=True)
            try:
                with path.open("xb") as out:
                    out.write(emitted)
            except FileExistsError:
                pass
        # Lib.antt also gets a module declaration. Compute its alternate
        # digest now so the audit need not decompress the pack a second time.
        lib = sha(raw.rstrip(b"\n") + b"\npub mod LeanText\n") if name.endswith("/src/Lib.antt") else None
        answers.append((name, key, stock, editable is not None, lib, counts))
    return answers


def generate(root, files, jobs, cache):
    plans = tasks(files, read(root / "packs.json"))
    run = partial(process, root=root, cache=cache)
    modules, mirrors, totals = {}, set(), Counter()
    with ProcessPoolExecutor(jobs) if jobs > 1 else nullcontext() as pool:
        for answers in (pool.map(run, plans) if pool else map(run, plans)):
            for name, key, stock, changed, lib, checked in answers:
                if key not in modules:
                    totals.update(checked)
                require(modules.setdefault(key, (stock, changed, lib)) == (stock, changed, lib), name)
                if changed and not name.startswith("variants/"):
                    mirrors.add(name + ".in")
    reading = root / "reading"
    require(modules.keys() == set(files.values()), "Missing module versions")
    actual = set()
    for path in reading.rglob("*"):
        require(not path.is_symlink(), f"Unexpected link in reading tree at {path}")
        if path.name.endswith(".antt.in"):
            actual.add(path.relative_to(reading).as_posix())
    table = digests(reading)
    require(mirrors == actual == {name + ".in" for name in table}, "Extra or missing editable files")
    for name, (raw, edit, stock) in table.items():
        require(raw == files[name] and modules[raw][0] == stock and
                digest(reading / (name + ".in")) == edit, f"Wrong file digest for {name}")
    require(dict(totals) == read(reading / "run.json")["comparison"], "Source comparison counts changed")
    print(f"Compared {totals['clauses']:,} changed signatures and bodies with the constructor export",
          file=sys.stderr)
    print(f"Matched {totals['strings']:,} literals ({totals['scalars']:,} Unicode scalars) in "
          f"{totals['modules']:,} distinct module versions", file=sys.stderr)
    return modules


def mapped_source(batch, modules):
    hashes = {rel: modules[key][0] for rel, (_, key) in batch["files"].items()}
    changes = sum(modules[key][1] for _, key in batch["files"].values())
    if changes:
        _, digest_key = batch["files"]["src/Lib.antt"]
        _, modified, lib = modules[digest_key]
        require(not modified and lib and "src/LeanText.antt" not in hashes, "Unexpected Lib.antt")
        hashes["src/Lib.antt"] = lib
        hashes["src/LeanText.antt"] = sha(lean_strings.LEAN_TEXT.encode("utf-8"))
    return source_key(hashes), changes


def check_one(root, cache, row, args):
    label = row["batch"]
    batch, _ = load_batch(manifest(root, label), label, row)
    with TemporaryDirectory(dir=cache) as tmp:
        folder = Path(tmp)
        for rel, (_, key) in batch["files"].items():
            target = folder / safe(rel)
            target.parent.mkdir(parents=True, exist_ok=True)
            entry = cache / key[:2] / key
            if rel == "src/Lib.antt":
                target.write_bytes(entry.read_bytes())
            else:
                os.link(entry, target)
        config = batch["project"]
        if row["changed"]:
            quote_project.enable(folder / "src")
            config["native-extensions"] = quote_project.EXTENSIONS
        if args.antt_root:
            lib = args.antt_root.resolve() / "lib"
            config["mounts"] = {"std": str(lib), "native": str(lib / "native")}
        (folder / "antt-project.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
        require(source_digest(folder) == row["source_sha256"], f"{label} stock files")
        result = quote_project.check(folder, args.jobs, args.workers, row["limit"], row["each"])
        return {"batch": label, "source_sha256": row["source_sha256"], **result}


def run_groups(root, cache, reports, args):
    # The exceptionally large Bible indexes get the full memory budget.
    smaller = [r for r in reports.values() if r["each"] < 70000]
    larger = [r for r in reports.values() if r["each"] >= 70000]
    for group, jobs in ((smaller, args.batches), (larger, 1)):
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futures = {pool.submit(check_one, root, cache, r, args): r["batch"] for r in group}
            try:
                for future in as_completed(futures):
                    print(json.dumps(future.result(), sort_keys=True), flush=True)
            except BaseException:
                for f in futures:
                    f.cancel()
                raise


def audit(root, args):
    reports, files = inventory(root)
    print(f"{len(reports):,} batches with two overlapping kernel reports each", file=sys.stderr)
    if args.inventory:
        return
    with TemporaryDirectory(prefix="reading-cache-") if (args.check or args.bundle) else nullcontext() as tmp:
        cache = Path(tmp) if tmp else None
        modules = generate(root, files, args.jobs, cache)
        for label, row in reports.items():
            data, _ = load_batch(manifest(root, label), label, row)
            key, count = mapped_source(data, modules)
            require(key == row["source_sha256"] and count == row["changed"], f"{label} stock source")
        print(f"All {len(modules):,} distinct module versions match their stock source digests", file=sys.stderr)
        if args.bundle:
            import bundle
            bundle.write(root, cache, reports, args.bundle, args.jobs)
        if args.check:
            run_groups(root, cache, reports, args)
