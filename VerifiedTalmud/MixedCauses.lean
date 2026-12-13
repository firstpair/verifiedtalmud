import VerifiedTalmud.Catalog

namespace Talmud.MixedCauses
open Catalog

/- SOURCE: Temurah 30b:24.
MODELING: Rava’s disputed mixed case only. Compare Eliezer’s restrictive answer and the other sages’ license. -/

def strictRule (p : Person) (permitted : Prop) (prohibited : Prop) (barred : Prop) := p=Person.eliezer ∧ (permitted ∧ prohibited → barred)

def lenient (permitted : Prop) (prohibited : Prop) (barred : Prop) := permitted ∧ prohibited → ¬barred

theorem disagreementDomain (permitted : Prop) (prohibited : Prop) (barred : Prop) : strictRule Person.eliezer permitted prohibited barred ∧ lenient permitted prohibited barred ↔ ¬(permitted ∧ prohibited) := by
  unfold strictRule lenient at *
  grind

theorem determinePosition (permitted : Prop) (prohibited : Prop) (barred : Prop) : permitted → prohibited → (strictRule Person.eliezer permitted prohibited barred ↔ barred) ∧ (lenient permitted prohibited barred ↔ ¬barred) := by
  unfold strictRule lenient at *
  grind

end Talmud.MixedCauses
