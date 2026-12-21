# Verified Talmud 1.1

[Read the two proof languages side by side](https://talmud.name/#proofs) · [Replay the AnTT proofs](AnTT/README.md) · [Theorem index](AnTT/theorems.json)

Explore both Talmuds through **108,090 results checked in Lean 4 and translated to AnTT**. Both AnTT kernels accepted every registered target. Each registered theorem has a source citation, an English title and a note on what it covers. The bilingual index includes 3,300 names, with separate links for people who occur in theorems and people connected to a result by an editor.

[Offline reader with Hebrew](https://github.com/firstpair/verifiedtalmud/releases/download/readable-antt-1/verified-talmud-reader-1.html) · [Original 1.1 index](https://github.com/firstpair/verifiedtalmud/releases/download/v1.1.0/verified-talmud-1.1.0-index.html) · [Lean and AnTT sources](https://github.com/firstpair/verifiedtalmud/releases/download/v1.1.0/verified-talmud-1.1.0-proofs.tar.gz) · [Release and data files](https://github.com/firstpair/verifiedtalmud/releases/tag/v1.1.0) · [Source editions and counts](index/README.md)

Open the HTML file in a current browser. Try **JT Terumot 8:3:29** under Passages, **Ahab** under Names or **Talmud.AhabDelay.overlap** under Proofs. Select **Compare** to see the Lean declaration next to its AnTT translation. The index, both declarations, theorem types, notes and source positions work offline. Links to complete files and translations open in a browser.

[In the pot-lid proof](AnTT/reading/sources/src/VerifiedTalmud/WorldAsALidForGehenna.antt.in#L167), a seven-word quotation starts with `"נמצא"`. On [Talmud.name](https://talmud.name/#about), **Reading** shows Hebrew, word lists and familiar operators. **Copy** takes the text on screen. Select **Source** first to copy the exact checked declaration.

[Read and edit quoted AnTT](AnTT/reading/README.md) · [Download stock AnTT projects](https://github.com/firstpair/verifiedtalmud/releases/download/readable-antt-1/verified-talmud-stock-antt-1.tar.zst) · [Checksums](https://github.com/firstpair/verifiedtalmud/releases/download/readable-antt-1/SHA256SUMS)

## Two ways to check the same result

* [Which Yoḥanan came to visit?](https://talmud.name/#proof/Talmud.TheTwoYohanansAtBetSherai.fatherAndVisitor?view=both&texts=1) puts the names in the Hebrew text next to the assignment of father and visitor. Follow the word numbers to the original paragraph or compare the English and French.
* [Why a pot lid?](https://talmud.name/#proof/Talmud.WorldAsALidForGehenna.consequence?view=both) shows one of the two proofs that needed [three small arithmetic lemmas](BIG_TALMUD_PROOFS.md). The two registered statements are unchanged from [1.0](https://github.com/firstpair/verifiedtalmud/releases/tag/v1.0.0).
* [How much daylight?](https://talmud.name/#proof/Talmud.David.royal_offset?view=both&texts=1) lets you check the units in the Russian and German readings of Berakhot 3b:15.
* [Can two identical spellings need different names?](https://talmud.name/#readings) follows 18 occurrences in 15 paragraphs. See [why a lookup by paragraph and spelling fails](https://talmud.name/#proof/Talmud.NameWitnesses.notByParagraph?view=both).
* [Three or six months?](https://talmud.name/#proof/Talmud.SailorInterval.firstMismatch?view=both&texts=1) compares two passages from Ketubot in Hebrew and English. [Two readings in brackets](https://talmud.name/#proof/Talmud.ComparisonWitnesses.switched?view=both&texts=1) show what changes when a proposed emendation is adopted.

The [AnTT distribution](AnTT/README.md) records 2,104 batches, their input hashes, exact sources and reported axioms. The kernels check the translated propositions using a native extension for natural numbers. Correspondence to Lean depends on the translator. See [Rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt) for the pinned software and [rattle.fast](https://rattle.fast/) for an introduction.

## What the figures count

Every numbered paragraph in the source editions has at least one explicit citation in the register, on its own or within a range. Ranges are inclusive. We count each paragraph once, even if many results cite it.

| Text | Tractates | Paragraphs cited | Cited on their own | Only in ranges |
| --- | ---: | ---: | ---: | ---: |
| Babylonian Talmud | 37 | 81,793 of 81,793 | 20,042 | 61,751 |
| Jerusalem Talmud | 39 | 12,252 of 12,252 | 8,749 | 3,503 |
| **Both** | **76** | **94,045 of 94,045** | **28,791** | **65,254** |

The count excludes citations that give only a folio side or chapter and halakhah. The register also includes 129 results citing the standalone Mishnah. They contribute no paragraphs to the table.

There is a second way to follow the source. In 33,049 Lean files, 66,391 lists of words have been checked against 61,421 original-language paragraphs. The [word list checker](index/README.md#checking-the-words-in-lean) compares each compiled list to the words at its recorded location. [An independent decoder](scripts/translated_words.py) checks the literal characters in the AnTT lists. That comparison covers the same 1,574,935 word occurrences, including repeats. It includes [65 supplementary context checks](AnTT/context/README.md) outside the theorem count. A paragraph can be cited without having any words quoted in the proof file.

A proof may check one inference, a numerical boundary, a difference between two reports or the order of a few words. A passage often has more to say. Reaching every paragraph by citation leaves open the fuller work of translating and formalizing its arguments. Lean checks the proposition under its stated assumptions. Interpreting the text, assigning names and judging what follows in practice require separate review.

## Where to start

| Question | Lean source | Registered results |
| --- | --- | --- |
| Which of two men named Yoḥanan was Yishmael’s father? | [The visit at Bet Sherai](VerifiedTalmud/TheTwoYohanansAtBetSherai.lean) | [Terumot 8:3:29](statements/TheTwoYohanansAtBetSherai.json) |
| Whose opinion did Yishmael follow at Usha? | [The second occurrence](VerifiedTalmud/TheTwoYohanansAtUsha.lean) | [Sanhedrin 1:2:30](statements/TheTwoYohanansAtUsha.json) |
| Why are there seven entries but six distinct spellings? | [Two occurrences of Jozabad](VerifiedTalmud/SevenNamesAndTwoJozabads.lean) | [Bava Batra 123b:3–4](statements/SevenNamesAndTwoJozabads.json) |
| How long did King Ahab delay his meal? | [The two times](VerifiedTalmud/AhabDelay.lean) | [Sanhedrin 10:2:5](statements/AhabDelay.json) |

### Other examples

The original group of models concerns damage caused by one's property in Bava Kamma, including Mishnah chapters 1, 2, 3, 5 and 6 with the related Gemara.

| File | Contents |
| --- | --- |
| `VerifiedTalmud/Damages.lean` | Horn (tam and muad), tooth, foot, pebbles, pit, fire, the three domains and the liability table |
| `VerifiedTalmud/Payment.lean` | Amounts and the limit on payment by a tam, with examples from Mishnah 3:9 |
| `VerifiedTalmud/Muad.lean` | How an ox becomes muad: Rabbi Meir against Rabbi Yehuda |
| `VerifiedTalmud/KalVachomer.lean` | Kal vachomer and dayo: Rabbi Tarfon against the Sages, and the case of Miriam |

Other groups include the following.

| Modules | Questions |
| --- | --- |
| Shema, Morning, Posture, David, Prayer, Doubt | Recitation windows, night watches, requirements and disagreements about prayer |
| Garment, Deposits, Ketubot | Division, competing claims and obligations |
| Pesachim, WitnessTime, Seder | Deadlines, discrepancies in testimony and the order of observance |
| Hanukkah, Twilight, NewYear, Rain, Sukkah | Festivals, time boundaries and calendars |
| Vessels, Hallel | Competing readings of the comparison with gold and the schedule of praise in Arakhin |
| RestInterval, FinalMonth | Elapsed time, night and day, and competing intervals in Jerusalem Niddah 4:4–5 |
| Peah, Sheaves, Mixtures, Terumot, Shekalim | Gleanings, agricultural quantities and contributions |
| Inheritance, Neighbors, Price, Proclamation | Inheritance shares, distances, price discrepancies and lost property |
| Boundaries, Beitzah, Shofar, Megillah, Yoma | Travel limits, sound sequences, reading dates and service order |
| Nazir, VowTime | Elapsed days, repeated terms and the language of vows |
| Lots, Courts | Moses’ lotteries and competing derivations of panel sizes |

The models record their assumptions and omissions in source comments.

## Names and statements

`Person.lean` gives participants stable keys. `Catalog.lean` and `CatalogAdditions.lean` export one value per directory entry. `Attribution.lean` relates named authorities to the opinions modeled in Bava Kamma. Here is an example for the Lean REPL.

```lean
import VerifiedTalmud
open Talmud
#check Catalog.«rabbi-meir»
#check BavaKamma.rule_for_person Catalog.«rabbi-meir» (Or.inl rfl)
```

Run `python3 scripts/export.py > statements.json` to rebuild and export the registered declarations. Lean resolves each theorem and checks its axiom dependencies. The export records named Person constants in each theorem type as direct links. Deduplicating those keys gives 2,799 entries used in the types of 84,222 theorems. A name can denote a speaker, a subject, a relative or a group. English summaries, links to sources and additional name associations are editorial. See [the extension guide](EXTENDING.md) for the passage workflow.

## Conventions

These comment markers distinguish the roles of assumptions.

* `SOURCE:` a rule taken from a cited text.
* `DISPUTE:` a disagreement between named authorities.  Each dispute is a
  parameter (`Opinions`, `MuadRule`), never a silent choice, so a theorem
  either holds for every opinion or names the one it needs.
* `MODELING:` a choice the sources do not force.

## Building

Use the pinned Lean 4.35.0 toolchain. The Lean library has no external dependencies. The Lean export and index tools use the Python standard library and Python 3.10 or later. For the AnTT audit and replay use Python 3.11 or later and zstd.

    lake build

For a second check, replay the declarations and their imports into a fresh Lean kernel environment.

    lake env leanchecker --fresh --verbose VerifiedTalmud

The exporter resolves each registered name to a theorem and allows only `propext`, `Quot.sound` and `Classical.choice` among its transitive axiom dependencies. The passage check below compares the export to the source dossiers, checks the locations of proof excerpts and recounts explicit paragraph citations.

```sh
python3 scripts/export.py > statements.json
python3 scripts/paragraphs.py --register statements.json --check
python3 scripts/test_paragraphs.py
```

For a count from the source dossiers alone, run `python3 scripts/paragraphs.py --check`. This mode needs no Lean installation. See [the index guide](index/README.md) to use a downloaded register, check the source editions or build the offline reader.

### Parallel check on a second Mac

Replace `HOST` with the SSH name of the build host. With SSH access, the pinned Lean toolchain and Python 3.10 or later on
the other Mac, run the following from this checkout.

    mkdir -p .lake
    scripts/remote-check.sh HOST HEAD --fresh > .lake/remote.json
    cmp .lake/remote.json statements.json

The script sends just the build inputs and statement dossiers from the chosen
commit. It excludes uncommitted edits. The remote host builds from source
with all logical CPUs available, replays changed modules against their imports and
runs the axiom and name audit concurrently. Each run uses a private directory
under `~/.cache/verifiedtalmud` and retains its logs. For the comparison, use
`statements.json` from the local export above or decompress the register
from the same release. The optional `--fresh` argument runs the whole
library through a fresh kernel concurrently with the per-module replay.

Lake supplies the transitive imports through each module’s setup file.
The host caches successful replays using the source, compiled object,
Lake dependency hash, toolchain version, both replay scripts and every
imported module’s signature. When the compiled imports are exactly the
standard Init pair and Catalog, parallel jobs share a single immutable
import environment. Each job replays just its own declarations from that
base. A different import list, different flags or a split object file
selects the toolchain’s per-module checker.

The root accepts imports only. Unregistered source files fail
the check. Run `python3 scripts/test_replay.py` to exercise updates to a
shared premise, a leaf and an invalidated proof in a disposable library.

### Parallel replay from an empty kernel

For a full preflight on the proof host after a successful Lake build,
use the shared-base checker alongside the usual dependency and axiom
checks. For example, on an 18-core Mac run

    lake env lean -j18 --run scripts/FreshLeaves.lean

The checker reads the compiled import graph once. It partitions the
aggregate declaration map into common dependencies and modules imported
only by the root. It rebuilds the common environment from an empty kernel,
then checks the independent modules in parallel against that immutable
environment. Every job must succeed. Identical generated equation lemmas
may occur in multiple modules. The checker compares them to the aggregate
declaration and replays each leaf's copy unless the common base provides it.

Each job can see all common dependencies. Keep the per-module import
replay to check the narrower declared imports. Keep the stock whole-root
fresh replay for publication. As in Lean's standard replay, unsafe and
partial declarations are skipped. Axiom checks and interpretation of the
source remain separate.

## Caveats

* The paragraph count tests numbered citations against the selected editions. Parallel printings can use different divisions. Early page references and Rambam references have not all been checked line by line.
* Names include variant readings and catalog headings that have no assigned passage. A match on a name does not by itself establish a historical identity.
* The project has not received a full scholarly review. Corrections to sources, translations and models are welcome.
