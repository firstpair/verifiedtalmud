"""Compare the 18 reviewed name positions in Lean and both AnTT batches.

Use --query to emit the Lean query and --compiled to compare its output.
This is a check of a small selected sample, without translation inference.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

if __package__:
    from . import paragraphs as p
    from . import translated_words as words
else:
    import paragraphs as p
    import translated_words as words
    sys.path.insert(0, str(p.ROOT))

from AnTT import replay

LABELS = {"rabbi-yochanan-b-napacha": "Yoḥanan", "rabbi-yonatan": "Yonatan"}
ENGLISH = (
    ("ComparisonWitnesses", "firstEn", "first_en"),
    ("ComparisonWitnesses", "secondEn", "second_en"),
    ("SailorInterval", "eastEn", "east_en"),
    ("SailorInterval", "westEn", "west_en"),
    ("AuthorityReadings", "blankEn", "blank_en"),
    ("AuthorityReadings", "kingsEn", "kings_en"),
    ("AuthorityReadings", "studyEn", "study_en"),
)
ROW = re.compile(r"record\s*\{\s*ref\s*=\s*([^;]+);\s*occurrence\s*=\s*(\d+);\s*"
                 r"offsets\s*=\s*([^;]+);\s*pointed\s*=\s*([^;]+);\s*venice\s*=\s*([^;]+);"
                 r"\s*original\s*=\s*([^}]+)\s*\}", re.S)
SAMPLE = "abbrev pub sample : List {0} Talmud-NameWitnesses-Row\nsample =\n"


def query():
    modules = {module for module, *_ in ENGLISH} | {"OccurrenceLookup"}
    yield "import Lean"
    for module in sorted(modules):
        yield "import VerifiedTalmud." + module
    for module, field, _ in ENGLISH:
        yield f"#eval IO.println (Lean.toJson Talmud.{module}.{field}).compress"
    yield "open Talmud Talmud.NameWitnesses Talmud.OccurrenceLookup"
    yield """#eval IO.println (Lean.toJson (sample.map fun r =>
            (r.ref, r.occurrence, r.offsets, [r.pointed, r.venice, r.original],
             (locate sample (position r)).map Person.slug))).compress"""


def records(text, evaluate, env):
    def row(match):
        ref, offset, pointed, venice, original = map(evaluate, match.group(1, 3, 4, 5, 6))
        p.require(all(isinstance(s, str) for s in [ref, pointed, venice, original])
                  and isinstance(offset, tuple) and len(offset) == 3 and
                  all(type(i) is int for i in offset), "Unrecognized name record")
        key = f"record{match.start()}"
        env[key] = (ref, int(match[2]), offset, pointed, venice, original)
        return key
    return ROW.sub(row, text)


def translated_sample(src):
    p.require(src.count(SAMPLE) == 1, "Missing or repeated AnTT sample")
    body = src.split(SAMPLE)[1].split("\n\n")[0]
    values = words.decode(body, records)
    p.require(isinstance(values, tuple) and len(values) == 18, "AnTT sample length")
    return list(values)


def lean_sample(source):
    sample, glossary = source.split("def decode : String → Option Person\n")
    table = {}
    keys = []
    for line in glossary.split("  | _ => none")[0].splitlines():
        keys.extend(re.findall(r'"([^"]+)"', line))
        if " => some «" in line:
            slug = line.split(" => some «")[1].split("»")[0]
            for key in keys:
                p.require(key not in table and slug in LABELS, "Unexpected spelling table")
                table[key] = slug
            keys.clear()
    p.require(not keys, "Unfinished spelling table")
    data, lines = [], []
    for i, line in enumerate(sample.splitlines(), 1):
        if line.startswith('  ⟨"Jerusalem Talmud '):
            ref, occurrence, offsets, *forms = json.loads("[" + line.split("⟨")[1].split("⟩")[0] + "]")
            data.append((ref, occurrence, tuple(offsets), *forms))
            lines.append(i)
    p.require(len(data) == len(set((r[0], r[1]) for r in data)) == 18 and
              len(set(r[0] for r in data)) == 15, "Lean sample keys")
    return data, table, lines


def compare(compiled=None):
    inputs = replay.read("inputs.json")
    path = "VerifiedTalmud/NameWitnesses.lean"
    source = (p.ROOT / path).read_bytes()
    p.require(sha256(source).hexdigest() == inputs[path], path)
    sample, table, lines = lean_sample(source.decode("utf8"))
    replay.variants = replay.read("packs.json")
    index = replay.read("theorems.json")
    for target in ["Talmud.NameWitnesses.notByParagraph", "Talmud.OccurrenceLookup.sufficient"]:
        batch = replay.read("batches/" + index[target][0] + ".json")
        record = batch["files"]["src/VerifiedTalmud/NameWitnesses.antt"]
        text = replay.source(*record).decode("utf8")
        p.require(translated_sample(text) == sample, f"Different name occurrences in {target}")
    if compiled:
        *english, checks = [json.loads(line) for line in compiled.read_text(encoding="utf8").splitlines()]
        for (module, _, symbol), expected in zip(ENGLISH, english, strict=True):
            path = p.ROOT / f"AnTT/sources/src/VerifiedTalmud/{module}.antt"
            digest, defs = words.definitions(path)
            batches = {v[0] for k, v in index.items() if k.startswith(f"Talmud.{module}.")}
            p.require(bool(batches), module)
            for label in batches:
                manifest = replay.read(f"batches/{label}.json")
                p.require(manifest["files"][f"src/VerifiedTalmud/{module}.antt"] ==
                          [f"sources/src/VerifiedTalmud/{module}.antt", digest], module)
            p.require(words.literal(defs[symbol][1]) == expected, f"{module}.{symbol}")
        expected = [[ref, [n, [list(pos), [tokens, table[tokens[0]]]]]]
                    for ref, n, pos, *tokens in sample]
        p.require(checks == expected, "Compiled name lookup")
    rows = []
    for line, (ref, n, pos, *forms) in zip(lines, sample, strict=True):
        labels = [LABELS[table[word]] for word in forms]
        rows.append(dict(source=ref, occurrence=n, offsets=list(pos), tokens=forms,
                         readings=labels, line=line))
    p.require(Counter((r["readings"][0], r["readings"][2]) for r in rows)
              == {("Yonatan", "Yoḥanan"): 14, ("Yoḥanan", "Yonatan"): 1,
                  ("Yoḥanan", "Yoḥanan"): 3}, "English differences")
    changes = [(r["source"], r["occurrence"]) for r in rows if r["readings"][0] != r["readings"][1]]
    p.require(changes == [("Jerusalem Talmud Maaser Sheni 1:1:19", 1)], "Edition differences")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--query", action="store_true", help="write Lean input to stdout")
    parser.add_argument("--compiled", type=Path, help="line-delimited output from that Lean query")
    parser.add_argument("--output", type=Path, help="write a new readings file instead of comparing the index")
    args = parser.parse_args()
    if args.query:
        print("\n".join(query()))
        return
    rows = compare(args.compiled)
    if args.output:
        with args.output.open("x", encoding="utf8") as file:
            json.dump(rows, file, indent=2, ensure_ascii=False)
            file.write("\n")
    else:
        p.require(rows == p.read(p.INDEX / "name-readings.json"), "Published readings differ")
    print("Matched all 18 positions in 15 paragraphs in Lean and two AnTT translations.")
    if args.compiled:
        print("Checked compiled lookups and seven additional English lists.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, TypeError, KeyError, OSError) as error:
        sys.exit(str(error))
