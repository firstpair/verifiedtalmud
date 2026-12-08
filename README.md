# Verified Talmud: a prototype

A fragment of Talmudic civil law, formalized in Lean 4, with machine-checked
theorems about it.

## The fragment

The laws of damage caused by one's property, from tractate Bava Kamma
(Mishnah chapters 1, 2, 3, 5 and 6 with the related Gemara):

| File | Contents |
| --- | --- |
| `VerifiedTalmud/Damages.lean` | Horn (tam and muad), tooth, foot, pebbles, pit, fire; the three domains; the liability table |
| `VerifiedTalmud/Payment.lean` | Amounts; a tam pays only "from its body"; the worked examples of Mishnah 3:9 |
| `VerifiedTalmud/Muad.lean` | How an ox becomes muad: Rabbi Meir against Rabbi Yehuda |
| `VerifiedTalmud/KalVachomer.lean` | Kal vachomer and dayo: Rabbi Tarfon against the Sages, and the case of Miriam |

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

The build has no errors, no warnings and no `sorry`.

## Caveats

* Mishnah references were checked against Sefaria's text.  Gemara page
  references and the Rambam references were written from memory and have not
  been checked line by line.
* The project has not been reviewed by a Talmud scholar.
