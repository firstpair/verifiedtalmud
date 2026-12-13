# Verified Talmud: a prototype

Selected disputes and inferences from the Mishnah and both Talmuds, formalized in Lean 4.

## The fragment

The laws of damage caused by one's property, from tractate Bava Kamma
(Mishnah chapters 1, 2, 3, 5 and 6 with the related Gemara):

| File | Contents |
| --- | --- |
| `VerifiedTalmud/Damages.lean` | Horn (tam and muad), tooth, foot, pebbles, pit, fire; the three domains; the liability table |
| `VerifiedTalmud/Payment.lean` | Amounts; a tam pays only "from its body"; the worked examples of Mishnah 3:9 |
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

`Person.lean` gives participants stable keys. `Catalog.lean` exports one value per Talmud.name entry. `Attribution.lean` relates named authorities to the opinions modeled in Bava Kamma. Here is an example for the Lean REPL.

```lean
import VerifiedTalmud
open Talmud
#check Catalog.«rabbi-meir»
#check BavaKamma.rule_for_person Catalog.«rabbi-meir» (Or.inl rfl)
```

Run `python3 scripts/export.py > statements.json` to rebuild and export the registered declarations. Lean resolves each theorem and checks its axiom dependencies. The export records named Person constants in each theorem type as direct links. The English summaries and associations with sources and names are editorial. See [the extension guide](EXTENDING.md) for the passage workflow.

## Conventions

Comments carry three markers:

* `SOURCE:` a rule taken from a cited text.
* `DISPUTE:` a disagreement between named authorities.  Each dispute is a
  parameter (`Opinions`, `MuadRule`), never a silent choice, so a theorem
  either holds for every opinion or names the one it needs.
* `MODELING:` a choice the sources do not force.

## Building

Lean 4.35.0, no dependencies (no Mathlib).

    lake build

For a second check, replay the declarations and their imports into a fresh Lean kernel environment.

    lake env leanchecker --fresh --verbose VerifiedTalmud

The exporter separately restricts axiom dependencies for every registered theorem. Neither check establishes the interpretation of a source passage.

### Parallel check on a second Mac

With SSH access, the pinned Lean toolchain and Python 3.10 or later on
the other Mac, run the following from this checkout.

    mkdir -p .lake
    scripts/remote-check.sh morrobay HEAD --fresh > .lake/remote.json
    cmp .lake/remote.json ../talmudname/public/statements.json

The script sends just the build inputs and statement dossiers from the chosen
commit. It excludes uncommitted edits. The remote host builds from source
with all logical CPUs available, replays changed modules against their imports and
runs the axiom and name audit concurrently. Each run uses a private directory
under `~/.cache/verifiedtalmud` and retains its logs. The comparison assumes
the site register was generated from the same proof sources. Keep the separate
fresh replay for the check from an empty environment. The optional
`--fresh` argument runs it concurrently on the remote Mac.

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

* Mishnah references were checked against Sefaria's text.  Gemara page
  references and the Rambam references were written from memory and have not
  been checked line by line.
* The project has not been reviewed by a Talmud scholar.
