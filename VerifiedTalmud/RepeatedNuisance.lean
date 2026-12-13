import VerifiedTalmud.Catalog

namespace Talmud.RepeatedNuisance
open Catalog
set_option autoImplicit false

def complaint (p : Person) (i s d : Prop) := p=«rav-yosef-b-chiyya» ∧ (i ∧ (¬s ∨ d))

theorem severity (i d : Prop) : (complaint «rav-yosef-b-chiyya» i True d ∧ ¬ complaint «rav-yosef-b-chiyya» i True False) ↔ i ∧ d := by
  unfold complaint at *
  grind

theorem relevance (i d : Prop) : (complaint «rav-yosef-b-chiyya» i False d ∧ ¬ complaint «rav-yosef-b-chiyya» i True d) ↔ i ∧ ¬d := by
  unfold complaint at *
  grind

end Talmud.RepeatedNuisance
