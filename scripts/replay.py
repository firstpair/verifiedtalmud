"""Incrementally replay the dependency closure of changes after a Lake build.

Run in an isolated checkout. Lake's generated importArts records include the
transitive imports. Fail closed on an orphan source or unfamiliar setup. Keep
the full fresh replay as an independent publication check.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = "VerifiedTalmud"
BUILD = Path(".lake/build")
CACHE = BUILD / "verified-replay.json"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inputs():
    # The root must remain an import-only file. Selecting its prefix in
    # leanchecker would replay every child even on a one-file edit.
    root = Path(ROOT + ".lean").read_text()
    if not all(re.fullmatch(r"import VerifiedTalmud\.\w+", line)
               for line in root.splitlines() if line.strip()):
        raise ValueError("The library root must contain only imports")
    setup = json.loads((BUILD / "ir" / (ROOT + ".setup.json")).read_text())
    sources = {ROOT + "." + p.stem: p for p in Path(ROOT).glob("*.lean")}
    if set(setup["importArts"]) != sources.keys():
        raise ValueError(f"Import closure differs from sources: {set(setup['importArts']) ^ sources.keys()}")
    signatures = {}
    imports = {}
    for name, source in sources.items():
        stem = source.with_suffix("")
        meta = json.loads((BUILD / "ir" / stem.with_suffix(".setup.json")).read_text())
        if meta["name"] != name or meta["isModule"] or meta["plugins"] or meta["dynlibs"]:
            raise ValueError(f"Unsupported module setup for {name}")
        imports[name] = sorted(meta["importArts"])
        obj = BUILD / "lib" / "lean" / stem
        trace = json.loads(obj.with_suffix(".trace").read_text())
        signatures[name] = [digest(source), digest(obj.with_suffix(".olean")), trace["depHash"]]
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    # Results from another checker implementation must not satisfy this run.
    checker = Path(__file__).with_name("ReplaySelected.lean")
    return signatures, imports, (version, digest(checker), digest(Path(__file__)))


def keys(signatures, imports, version):
    return {name: sha256(json.dumps([version, sig, [(dep, signatures[dep])
            for dep in imports[name]]], sort_keys=True).encode()).hexdigest()
            for name, sig in signatures.items()}


def replay():
    current = keys(*inputs())
    prior = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    pending = sorted(name for name in current if prior.get(name) != current[name])
    print(f"{len(pending)} modules need replay, {len(current)-len(pending)} reused", file=sys.stderr)
    if not pending:
        return
    expected = set(pending)
    selected = BUILD / "replay-names"
    selected.write_text("".join(name + "\n" for name in pending))
    checker = Path(__file__).with_name("ReplaySelected.lean")
    with (BUILD / "replay.log").open("w") as stream:
        subprocess.run(["lake", "env", "lean", str(checker)],
                       env={**os.environ, "VERIFIED_REPLAY_NAMES": str(selected)},
                       stdout=stream, check=True)
    checked = {line.removeprefix("replaying ") for line in (BUILD / "replay.log").read_text().splitlines()
               if line.startswith("replaying ")}
    if checked != expected:
        raise RuntimeError(f"Unexpected replay set: {checked ^ expected}")
    if keys(*inputs()) != current:
        raise RuntimeError("Inputs changed during replay")
    tmp = CACHE.with_suffix(".tmp")
    tmp.write_text(json.dumps(current, sort_keys=True))
    tmp.replace(CACHE)
    print(f"Replayed {len(checked)} modules", file=sys.stderr)


if __name__ == "__main__":
    replay()
