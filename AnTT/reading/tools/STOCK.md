# Read a checked AnTT project

Every directory under `proofs/` is a separate, complete `ml` project. Open `theorems.json` to see the available Lean names. The first field in each entry gives its batch. From the second field, drop the leading `sources/` to find the file inside that batch.

Use Python 3.11 or later to locate one declaration and check its project's file digest.

```sh
python3 -B stock.py LEAN_NAME
```

To run the two kernels, use Linux with `antt` and `antt-core` on `PATH` from [the stock Rattle revision](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). Supply the directory containing `lib/`.

```sh
python3 -B stock.py LEAN_NAME --check --antt-root "$HOME/src/rattle/antt" -j 4
```

You may also use `--batch LABEL` in place of a theorem name. `--audit` checks every project's file digest without running proofs. The archived `checks.jsonl` contains both kernel reports for each batch. Each pair used one fresh read-only cache. The verifier checks the class of native extensions, the expected item count, omissions, overlap and cache integrity.

The stock source represents a word with `strLit`, a list with brackets and a prefix with `∷`. The transparent definitions live in `src/LeanText.antt`. The pinned lexer requires escapes for Hebrew letters. The editable `.antt.in` files in the repository show the same scalars directly. Neither the proof kernel nor the executable needs a patch.

Files with identical bytes may share storage through hard links. Treat this download as read-only. Copy the selected batch to a new directory before experimenting. The original checks apply only to the recorded source bytes.

The input export, editable sources, statement locations and original axiom reports are available from [the repository](REPO_URL/tree/readable-antt-1/AnTT/reading). For questions of wording or interpretation, start with the linked Lean claims and the underlying texts.
