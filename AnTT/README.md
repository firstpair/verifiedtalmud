# AnTT proofs for Verified Talmud

All **108,090** targets passed both AnTT kernels in 2,104 batches. The [theorem index](theorems.json) maps each Lean name to its batch, AnTT source location, translated symbol and reported axioms. The [summary](summary.json) groups the results by axiom use.

## Find and replay a proof

Run these commands from the repository root with Python 3.11 or later and zstd on PATH. Choose a fresh extraction directory.

```sh
python3 AnTT/replay.py --audit
python3 AnTT/replay.py Talmud.WorldAsALidForGehenna.consequence --extract /tmp/verified-talmud --antt-root "$HOME/src/rattle/antt"
```

The audit checks input and translated file hashes, batch membership, totals, source declarations and axiom counts. For a web reader, run `python3 AnTT/replay.py --links /tmp/antt-links.json` to export each Lean name and its repository-relative AnTT path with a line anchor. Prefix each path with the GitHub blob URL for the same commit. To check the proof itself, use the antt and antt-core binaries from [Rattle revision 3237c14](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). Omit --antt-root above for a verifier with the library installed under /opt/antt.

```sh
cd /tmp/verified-talmud || exit 1
export ANTT_CACHE_DIR="$PWD/cache"
mkdir "$ANTT_CACHE_DIR" &&
antt check -j 1 --memory-limit 4GiB --step-limit 500000000 src &&
antt-core --kernel both -j 1 --memory-limit 4GiB --step-limit 500000000 \
  --arena-nodes 1073741823 --allow-native-ext nat \
  --allow-axioms Prim.Axiom.ac,Prim.Axiom.lem,ml.Base.Choice.eps "$ANTT_CACHE_DIR"
```

These limits are for the example. Larger batches may need more memory. The allowlist is shared across batches. Consult the index for each target's actual axiom report.

## What the checks cover

The translator exported Lean 4.35.0 declarations and their dependencies. Each batch passed with an empty omission report. Kernel acceptance establishes the translated propositions under their premises, axioms and native natural-number extension. Correspondence to the original Lean statements depends on the translator. Interpretation of the underlying texts remains an editorial question.

The base identifier is `9ff67c7907c670927e0779bbe252638bd9e3b797`. The base commit precedes the [three helper lemmas](../BIG_TALMUD_PROOFS.md) used in the final two proofs. The input hashes include that change. The count covers registered targets. Auxiliary declarations are checked as dependencies. See [inputs.json](inputs.json) for individual SHA-256 digests.

Browse [sources](sources/src) directly. Different batches can generate different contents for the same module. Each batch manifest records its exact files and hashes, project configuration, original archive digest, targets and verdict. Alternate files are stored in zstd blocks, with byte offsets and lengths in packs.json. Extract a single batch before compiling to restore its imports.
