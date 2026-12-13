#!/usr/bin/env python3
"""Build VerifiedTalmud, check statements/*.json and print enriched JSON.

Usage: python3 scripts/export.py > statements.json
Requires only Python 3.10+ and the project's Lean toolchain. Files are trusted
editorial inputs. Lean verifies the theorems, not the source interpretations.
"""

from functools import cache
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def statements():
    seen = set()
    for path in sorted((ROOT / "statements").glob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, list):
            raise ValueError(f"{path} must contain an array")
        for i, row in enumerate(data, start=1):
            label = f"{path.name} row {i}"
            if not isinstance(row, dict):
                raise ValueError(f"{label} must be an object")
            for key in ("theorem", "title", "source", "url", "note"):
                if not nonempty(row.get(key)):
                    raise ValueError(f"{label} needs a nonempty {key}")
            if not row["url"].startswith(("https://www.sefaria.org/", "https://sefaria.org/")):
                raise ValueError(f"{label} needs an HTTPS Sefaria source URL")
            if not isinstance(row.get("people"), list) or not all(map(nonempty, row["people"])):
                raise ValueError(f"{label} needs a list of people slugs")
            name = row["theorem"]
            if any(c.isspace() for c in name) or name in seen:
                raise ValueError(f"{label} has malformed or duplicate theorem {name!r}")
            seen.add(name)
            yield row


def check_built(names):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "names"
        path.write_text("".join(name + "\n" for name in names), encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", "scripts/Export.lean"],
            cwd=ROOT, env={**os.environ, "VERIFIED_TALMUD_NAMES": str(path)},
            stdout=subprocess.PIPE, encoding="utf-8",
        )
    if proc.returncode:
        sys.stderr.write(proc.stdout)
        raise SystemExit(proc.returncode)
    records = [json.loads(line) for line in proc.stdout.splitlines()]
    if [record["theorem"] for record in records] != names:
        raise ValueError("Lean did not resolve every theorem by the exact name requested")
    return records


@cache
def source(module):
    # Lean positions count Unicode code points, not UTF-8 bytes.
    path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
    return path.read_text(encoding="utf-8").split("\n")


def enrich(row, record):
    lines = source(record["module"])
    start, col = record["start"]
    end, stop = record["end"]
    snippet = lines[start - 1:end]
    snippet[-1] = snippet[-1][:stop]
    snippet[0] = snippet[0][col:]
    return {**row, "direct": record["direct"], "type": record["type"], "proof": "\n".join(snippet),
            "module": record["module"], "line": start}


def main():
    subprocess.run(["lake", "build", "VerifiedTalmud"], cwd=ROOT, stdout=sys.stderr, check=True)
    export_built()


def export_built():
    """Audit the current build after the caller has successfully built this revision."""
    rows = list(statements())
    if not rows:
        raise ValueError("No statements registered")
    records = check_built([row["theorem"] for row in rows])
    result = [enrich(row, record) for row, record in zip(rows, records, strict=True)]
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
