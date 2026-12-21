"""Pack one complete stock project per batch, sharing identical files in a tar archive."""
from io import BytesIO
import json
from pathlib import Path
import os
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from collection import digest, load_batch, manifest, read, require, safe, sha, source_key
from lean_strings import LEAN_TEXT
from quote_project import EXTENSIONS


def archive(tar, root, cache, reports, prefix):
    tools = root / "reading/tools"
    stored = {}
    # All files carry the completion time of the last check in this set.
    timestamp = int(max(r["finished"] for r in reports.values()))

    def add(name, *, data=None, file=None, key=None, share=False):
        name = prefix + "/" + str(safe(name))
        item = tarfile.TarInfo(name)
        item.mode = 0o444
        item.mtime = timestamp
        if share and key in stored:
            item.type = tarfile.LNKTYPE
            item.linkname = stored[key]
            tar.addfile(item)
        else:
            if data is None:
                data = file.read_bytes()
            if key is not None:
                require(sha(data) == key, f"Content changed during export at {name}")
            item.size = len(data)
            tar.addfile(item, BytesIO(data))
            if share:
                stored[key] = name

    info = read(root / "reading/run.json")
    require(info["complete"] and info["batches"] == len(reports), "Incomplete stock evidence")
    repo = "verifiedtalmud" if "context" in reports else "verifiedbible"
    example = ("Talmud.WorldAsALidForGehenna.consequence" if repo == "verifiedtalmud"
               else "Bible.Quotations.shared_AaronAscent_words_17")
    doc = (tools / "STOCK.md").read_text(encoding="utf-8")
    doc = doc.replace("REPO_URL", "https://github.com/firstpair/" + repo).replace("LEAN_NAME", example)
    add("README.md", data=doc.encode("utf-8"))
    add("stock.py", file=tools / "stock.py")
    for path in ("checks.jsonl", "run.json"):
        add(path, file=root / "reading" / path)
    for path in ("LICENSE", "NOTICE", "collection.py", "kernel_pair.py", "quote_project.py", "lean_strings.py"):
        add("tools/" + path, file=tools / path)
    add("theorems.json", file=root / "theorems.json")

    hashed = {}
    for label, report in sorted(reports.items()):
        batch, _ = load_batch(manifest(root, label), label, report)
        base = "proofs/" + str(safe(label)) + "/"
        config = batch["project"]
        config["mounts"] = {"std": "/opt/antt/lib", "native": "/opt/antt/lib/native"}
        hashes = {}

        def module(rel, data):
            hashes[rel] = sha(data)
            add(base + rel, data=data, key=hashes[rel], share=True)

        for rel, (_, raw) in sorted(batch["files"].items()):
            path = cache / raw[:2] / raw
            if report["changed"] and rel == "src/Lib.antt":
                module(rel, path.read_bytes().rstrip(b"\n") + b"\npub mod LeanText\n")
            else:
                if raw not in hashed:
                    hashed[raw] = digest(path)
                hashes[rel] = hashed[raw]
                add(base + rel, file=path, key=hashed[raw], share=True)
        if report["changed"]:
            config["native-extensions"] = EXTENSIONS
            module("src/LeanText.antt", LEAN_TEXT.encode("utf-8"))
        require(source_key(hashes) == report["source_sha256"], f"Different project for {label}")
        add(base + "antt-project.json", data=(json.dumps(config, indent=2) + "\n").encode("utf-8"))


def write(root, cache, reports, output, jobs):
    require(output.name.endswith(".tar.zst") and not output.exists() and not output.is_symlink(),
            "Choose a fresh .tar.zst file")
    prefix = "verified-talmud-stock" if "context" in reports else "verified-bible-stock"
    output = output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=output.parent, prefix=".stock-") as tmp:
        dest = Path(tmp) / "stock.tar.zst"
        command = ["zstd", "-q", "-9", "-T" + str(min(jobs, 8)), "-o", str(dest), "-"]
        with subprocess.Popen(command, stdin=subprocess.PIPE) as compressor:
            with compressor.stdin as stream:
                with tarfile.open(fileobj=stream, mode="w|", format=tarfile.PAX_FORMAT) as tar:
                    archive(tar, root, cache, reports, prefix)
            require(compressor.wait() == 0, "Compression failed")
        os.link(dest, output)  # exclusive publish on the same filesystem
    print(f"{digest(output)}  {output.name}")
