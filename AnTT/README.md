# AnTT proofs for Verified Talmud

All **108,090** targets passed both AnTT kernels in 2,104 batches. The [theorem index](theorems.json) maps each Lean name to its batch, AnTT source location, translated symbol and reported axioms. The [summary](summary.json) groups the results by axiom use.

## Read a proof in its original language

[Read the seven words of the pot-lid proof](https://talmud.name/#proof/Talmud.WorldAsALidForGehenna.consequence?view=both). On [Talmud.name](https://talmud.name/#about), **Reading** shows Hebrew, word lists and familiar operators. **Copy** takes the text on screen. Select **Source** first to copy the exact checked declaration.

The [reading guide](reading/README.md) explains the editable `.antt.in` files and the [complete stock AnTT projects](https://github.com/firstpair/verifiedtalmud/releases/download/readable-antt-1/verified-talmud-stock-antt-1.tar.zst). The bridge converts quoted Hebrew to Unicode escapes for the stock lexer. You can look up a declaration from the repository root with Python 3.11 or later.

```sh
python3 -B AnTT/quoted.py Talmud.WorldAsALidForGehenna.consequence
```

Each [stock project check](reading/run.json) covers the same targets and axiom policy as its original batch. Both stock kernels ran in parallel on one read-only cache per batch. The [original archive](sources/src) and its receipts stay available for the commands below.

## Find and replay a proof

Run these commands from the repository root with Python 3.11 or later and zstd on PATH. Choose a fresh extraction directory.

```sh
python3 AnTT/replay.py --audit
python3 AnTT/replay.py Talmud.WorldAsALidForGehenna.consequence --extract /tmp/verified-talmud --antt-root "$HOME/src/rattle/antt"
```

The audit checks input and translated file hashes, batch membership, totals, source declarations and axiom counts. It also checks the supplementary context batch separately. For a web reader, run `python3 AnTT/replay.py --links /tmp/antt-links.json` to export each Lean name and its repository-relative AnTT path with a line anchor. Prefix each path with the GitHub blob URL for the same commit. To check the proof itself, use the antt and antt-core binaries from [Rattle revision 3237c14](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). Omit --antt-root above for a verifier with the library installed under /opt/antt.

```sh
(
cd /tmp/verified-talmud || exit 1
export ANTT_CACHE_DIR="$PWD/cache"
mkdir "$ANTT_CACHE_DIR" || exit 1
antt check -j 1 --memory-limit 4GiB --step-limit 500000000 src || exit 1
chmod -R a-w "$ANTT_CACHE_DIR" || exit 1
trap 'chmod -R u+w "$ANTT_CACHE_DIR"' EXIT
check_kernel() {
  antt-core --kernel "$1" -j 1 --memory-limit 4GiB --step-limit 500000000 \
    --arena-nodes 1073741823 --allow-native-ext nat \
    --allow-axioms Prim.Axiom.ac,Prim.Axiom.lem,ml.Base.Choice.eps "$ANTT_CACHE_DIR"
}
check_kernel new >new.log &
first=$!
check_kernel proved >proved.log &
second=$!
status=0
wait "$first" || status=1
wait "$second" || status=1
cat new.log proved.log
test "$status" = 0
)
```

These limits are for the example. Larger batches may need more memory. The allowlist is shared across batches. Consult the index for each target's actual axiom report.

## What the checks cover

The translator exported Lean 4.35.0 declarations and their dependencies. Each batch passed with an empty omission report. Kernel acceptance establishes the translated propositions under their premises, axioms and native natural-number extension. Correspondence to the original Lean statements depends on the translator. Interpretation of the underlying texts remains an editorial question.

The base identifier is `9ff67c7907c670927e0779bbe252638bd9e3b797`. The base commit precedes the [three helper lemmas](../BIG_TALMUD_PROOFS.md) used in the final two proofs. The input hashes include that change. The count covers registered targets. Auxiliary declarations are checked as dependencies. See [inputs.json](inputs.json) for individual SHA-256 digests.

Browse [sources](sources/src) directly. Different batches can generate different contents for the same module. Each batch manifest records its exact files and hashes, project configuration, original archive digest, targets and verdict. Alternate files are stored in zstd blocks, with byte offsets and lengths in packs.json. Extract a single batch before compiling to restore its imports.

## Replay the release

[Compare the two proofs online](https://talmud.name/#proof/Talmud.WorldAsALidForGehenna.consequence?view=both) or [learn about AnTT at rattle.fast](https://rattle.fast/). The [acceptance guide](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/what-accepted-says.md) describes what each kernel checks.

With the pinned binaries on PATH, the following commands run the same verification as the manual example. Run from the repository root. Each batch gets its own empty cache. If your library is installed at `/opt/antt/lib`, omit `--antt-root` and its argument.

```sh
python3 AnTT/check.py Talmud.WorldAsALidForGehenna.consequence --antt-root "$HOME/src/rattle/antt"
python3 AnTT/check.py --context --parallel-kernels --antt-root "$HOME/src/rattle/antt"
python3 AnTT/check.py --all --antt-root "$HOME/src/rattle/antt" > replay.jsonl
python3 AnTT/check.py --compare replay.jsonl
```

A full run includes the 2,104 registered batches and one [supplementary batch](context/README.md). It can take many hours. Both kernels run **in parallel** by default. The explicit `--parallel-kernels` flag also works with the earlier release. If memory cannot accommodate both processes, pass `--serial-kernels "memory limit"` and retain the reason from standard error.

The runner builds each cache once and makes it read-only. Two processes open it, one with `--kernel new` and the other with `--kernel proved`. Both must exit successfully, check the expected item count and report zero omissions. The runner also verifies that the cache contents stayed the same and that the parallel calls overlapped. Both modes produce the same record format.

Use `--jobs 2` to work on two batches at once. Combining it with `--parallel-kernels` can launch four kernel processes. Budget memory for each process. The default limit is 8 GiB per process, reduced to 4 GiB for the two pot-lid proofs. To change it pass the same `--memory-limit` to both the runner and the comparison.

Each JSON line records a batch name, SHA-256 of the manifest, number of targets, memory limit, items per kernel and the joint outcome. A failed batch sends an error to standard error and the command exits unsuccessfully. The comparison checks for missing, repeated or inconsistent records, independently of their order. Use it with the [published report](https://github.com/firstpair/verifiedtalmud/releases/download/v1.1.0/verified-talmud-1.1.0-antt-checks.jsonl) to check the report without running the kernels. For a new kernel verification, run `--all`.

Of the 108,090 targets, 79,818 report `Prim.Axiom.lem` alone and 28,270 also report `ml.Base.Choice.eps`. Two report no axioms, [FieldVegetables.same_years](https://talmud.name/#proof/Talmud.FieldVegetables.same_years?view=both) and [InscribedStones.successful_copy](https://talmud.name/#proof/Talmud.InscribedStones.successful_copy?view=both). All use the same verifier policy, including the native natural-number extension. The axiom report is separate from the list of allowed operations.
