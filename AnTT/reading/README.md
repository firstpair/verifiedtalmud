# Reading AnTT in Verified Talmud

In [the pot-lid proof](sources/src/VerifiedTalmud/WorldAsALidForGehenna.antt.in#L167), take seven words after the first thirty. The result is

```text
[ "נמצא", "כל", "העולם", "כולו", "ככיסוי", "קדירה", "לגיהנם" ]
```

The first word is `נמצא`. Each quoted word reads right to left. The list advances through the argument in source order. [Read the Lean and AnTT proofs together](https://talmud.name/#proof/Talmud.WorldAsALidForGehenna.consequence?view=both) or [download the standalone reader](https://github.com/firstpair/verifiedtalmud/releases/download/readable-antt-1/verified-talmud-reader-1.html). The offline version carries the same index and proof data as release 1.1.0. Its **Copy checked source** button always takes the archived declaration.

## Which text am I seeing?

| Where | What you can do |
| --- | --- |
| [Talmud.name](https://talmud.name/#about) | Use **Reading** for Hebrew, word lists and common mathematical operators. **Copy** takes the text in view. Select **Source** first to copy the exact archived declaration. |
| [Editable inputs](sources/src) | Read or edit `.antt.in` files with Hebrew between quotes. The bridge accepts these files. |
| [Stock projects](https://github.com/firstpair/verifiedtalmud/releases/download/readable-antt-1/verified-talmud-stock-antt-1.tar.zst) | Open a complete `.antt` project per batch. Run it on unmodified AnTT. The [checksums](https://github.com/firstpair/verifiedtalmud/releases/download/readable-antt-1/SHA256SUMS) cover the download. |
| [Original archive](https://github.com/firstpair/verifiedtalmud/tree/9c3c53ca9625a0774bb0a40c7a3e5dc1c3160776/AnTT) | Inspect the original constructor spellings, manifests and their line references. |

The pinned AnTT lexer rejects raw Hebrew letters even between quotes. The stock files encode them with scalar escapes. Native AnTT text and Lean’s translated `String` have different types. The transparent `LeanText` definitions convert between them. They use the stock `nat`, `char` and `string` extensions. The axiom allowlist stays the same. Literal word lists use brackets. A shared tail stays visible in an expression such as `("one" ∷ "two" ∷ s3)`. Computed values keep their computations.

## Match the reader’s line links

In the web reader, **Quoted input** leads to the editable declaration. **Quoted words** opens the input list behind a cited phrase. For [the bride at twilight](https://talmud.name/#proof/Talmud.GreetingTheBrideAtTwilight.textualCase?view=both), the phrase crosses a page boundary. The two links take you to the two source lists in order.

Quoting changes line numbers. [The line mapper](tools/map_lines.py) checks the names and order of all 260,821 public declarations in the edited files against the archive. It writes 64 small compressed maps for [the site](https://github.com/firstpair/talmudname). The site fetches one map at a time. The offline reader includes them in the download.

```sh
python3 -B AnTT/reading/tools/map_lines.py --shards quoted-lines
python3 -B AnTT/reading/tools/map_lines.py --shards quoted-lines --check
python3 -B AnTT/quoted.py --links by-name.json
```

The last command locates every registered result by its Lean name, translated symbol and source file. Use fresh output paths when writing maps or links. The check accepts an existing directory.

## Find a theorem

From the repository root, use Python 3.11 or later. The first command prints the declaration and its location. The other two show the matching stock and archived spellings. Some modules exceed GitHub’s preview limit.

```sh
python3 -B AnTT/quoted.py Talmud.WorldAsALidForGehenna.consequence
python3 -B AnTT/quoted.py Talmud.WorldAsALidForGehenna.consequence --spelling stock
python3 -B AnTT/quoted.py Talmud.WorldAsALidForGehenna.consequence --spelling original
```

The [index](../theorems.json) contains all 108,090 Lean names. `--links locations.json` produces a new table of reading paths, line numbers and symbols. A module without a changed literal keeps its original file. Line numbers can differ between forms.

## Rebuild, edit and check

Use Linux, `zstd` and the [pinned stock AnTT tools](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt) with `antt` and `antt-core` on `PATH`. Adjust the library path and choose new output directories. The layout tools are included here.

```sh
python3 -B AnTT/quoted.py Talmud.WorldAsALidForGehenna.consequence \
  --extract /tmp/talmud-lid --antt-root "$HOME/src/rattle/antt" --check -j 4
cp -R /tmp/talmud-lid/reading /tmp/talmud-lid-edits
# Edit a .antt.in file under /tmp/talmud-lid-edits/src
python3 -B AnTT/quoted.py Talmud.WorldAsALidForGehenna.consequence \
  --edits /tmp/talmud-lid-edits --extract /tmp/talmud-lid-new \
  --antt-root "$HOME/src/rattle/antt" --check -j 4
```

A batch can use a different version of a dependency from the one in another batch. Extraction follows its original manifest and checks the assembled stock files against the published digest. A run with `--edits` is a new experiment. Read the changed statement before interpreting the result. Changing both a claim and its proof can produce a different valid theorem.

For a small experiment in `src/VerifiedTalmud/WorldAsALidForGehenna.antt.in`, find `pub consequence`. Replace the first `"נמצא"` in that statement with `"\u{5e0}מצא"`, spelling the first letter with an escape. This produces identical stock source. Change only that occurrence to `"במצא"` and the proof fails during elaboration. The list then starts with a different letter from the one taken from the paragraph.

## Open the stock download

Download the stock archive and `SHA256SUMS` from [the release](https://github.com/firstpair/verifiedtalmud/releases/tag/readable-antt-1). In a fresh directory with `zstd`, `tar` and Python, verify the download and open one proof.

```sh
grep '  verified-talmud-stock-antt-1\.tar\.zst$' SHA256SUMS | shasum -a 256 -c -
zstd -qdc verified-talmud-stock-antt-1.tar.zst | tar xf -
cd verified-talmud-stock
python3 -B stock.py Talmud.WorldAsALidForGehenna.consequence
python3 -B stock.py --audit
```

The lookup reports the translated symbol and the line where it starts. The audit checks the stock project files and locates every indexed declaration. Use `--check --antt-root "$HOME/src/rattle/antt"` with a theorem name on Linux to run both kernels. Files in different batches can share storage through hard links. Use a fresh copy for experiments.

## Check the text

The [term comparison](tools/compare_terms.py) walks corresponding declarations in order. It expands recognized abbreviations for characters, strings and lists, then compares the resulting tokens. It checked 280,613 changed signatures and bodies. This gives a separate way to catch a change to a claim that might still have a valid proof.

The [literal comparison](tools/collection.py) decodes both spellings and checks the order of every Unicode scalar. Across 38,029 distinct changed module versions, it matched 2,825,598 quoted values containing 13,878,816 scalars. Of these values, 2,701,397 contain a Hebrew letter and 394,900 contain a Hebrew combining mark.

These counts include individual characters, character lists and alternate versions of the same module. A repeated word counts each time it occurs in the source. A dependency used in several batches counts once per distinct source digest. The `comparison` fields in [run.json](run.json) give the expected totals for `--audit`.

## Check the collection

The [run summary](run.json) and [paired reports](checks.jsonl) cover 2,104 batches with 108,090 registered targets and one supplementary batch of 65 word-list checks. Both kernels ran concurrently on the same frozen cache for every batch. Each checked 18,800,984 items across the collection. Shared dependencies are counted once per batch. The helper adds six checked items per batch. The original receipts still describe the archived sources.

The [file table](digests.tsv) connects each changed primary or context module with its original, editable and stock SHA-256 digests. These 35,488 files contain 2,377,723 folded string occurrences, 288,082 closed word lists and 9,379 prefixes with a shared tail. They include 74,476 registered declarations. Alternate versions are rebuilt from the packed archive. The full audit processes 72,887 distinct module versions, including those variants.

```sh
python3 -B -m unittest discover -s AnTT/reading/tools
python3 -B AnTT/reading/tools/compare_words.py -j 4
python3 -B AnTT/quoted.py --inventory
python3 -B AnTT/quoted.py --audit -j 4
python3 -B AnTT/quoted.py --audit --bundle verified-talmud-stock-antt-1.tar.zst -j 4
python3 -B AnTT/quoted.py --audit --check -j 2 --workers 1 --batches 2 \
  --antt-root "$HOME/src/rattle/antt" > fresh-pairs.jsonl
```

The word check uses [the archive decoder](../../scripts/translated_words.py) to read the original constructor expressions. It compares those lists with the quoted words and the lengths in the quotation index. It covers all 66,391 indexed lists in 33,058 AnTT files, with 1,574,935 words in order. For the separate comparison against source editions and compiled Lean values, see [the index guide](../../index/README.md).

`--inventory` validates the recorded counts, manifest digests and overlap. `--audit` also rebuilds every distinct module, compares the editable inputs byte for byte, independently decodes the quoted text in both forms and checks each batch’s stock source digest. The digest covers the sorted pairs of relative source path and SHA-256, serialized as compact JSON. `--bundle` exports the stock projects. Only `--check` runs the proof tools. Reserve several gigabytes of temporary storage for the last two commands. A full kernel replay can take hours. Budget for both kernels per batch. The largest batches run one at a time.

The layout digest in each report identifies the bridge used for that run. The final bridge additionally folds characters whose types were implicit in the export, such as the yod in [the plant name `גרגיר`](sources/src/VerifiedTalmud/YomaPlantWord.antt.in#L276). We reran both kernels on every batch whose source bytes changed. Regeneration uses the final bridge for the whole collection. Every result must still match the digest of the source checked for that batch.

The [quoted-string tools](tools/lean_strings.py) are included from [the bridge revision](https://github.com/alexy/rattle/tree/7d34e981a43bdce01a84eb2415d0bfcce16b210b/antt/mathlib/tools). They change how the translated terms are written. The original human choices of premises, transcription and interpretation still require review.
