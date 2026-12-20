# The 65 additional word lists

A Lean file can quote a whole paragraph and use just a few words in a registered result. A translator that follows the dependencies of that result may never encounter the rest of the context. The original 2,104 batches include 66,326 of the 66,391 literal lists in [the quotation index](../../index/quotations.json).

[ContextWords.lean](ContextWords.lean) imports the 58 modules containing the other 65 lists. For each list, the right side is the exact sequence at the recorded offsets in the pinned edition. Each equality uses Lean’s decision procedure. These 901 word occurrences come from 59 paragraphs. They are supplementary checks outside the 108,090 registered results.

The [manifest](manifest.json) records the Lean inputs, translated files, checks, symbols and reported axiom for each target. Both AnTT kernels accepted all 351 declarations and checked 4,882 items each. Each target reports `Prim.Axiom.lem`. The files under `src` belong to this translation only. Its short symbols can differ from those in other batches.

## Recheck the evidence

From the repository root, after building Lean, run the following. The last two commands use the [pinned AnTT tools](../README.md) and library. Choose a new extraction directory. If your AnTT tree is installed elsewhere, supply `--antt-root /path/to/antt` to each AnTT script.

```sh
lake env lean -E hasSorry AnTT/context/ContextWords.lean
python3 AnTT/replay.py --context --extract /tmp/talmud-context
python3 AnTT/check.py --context
```

To check the source editions as well, run [the three-way comparison](../../index/README.md#checking-the-words-in-antt). A match establishes the exact code points in these lists. It leaves questions about reading and interpretation to the reader.
