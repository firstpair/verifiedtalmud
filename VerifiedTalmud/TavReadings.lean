import VerifiedTalmud.Catalog

namespace Talmud.TavReadings
open Catalog
set_option autoImplicit false

def tav (p : Person) (l t d : Prop) := p=«rav» ∧ ((l → t) ∧ (d → t) ∧ ¬(l ∧ d))

theorem opposite (l t d : Prop) (h : tav «rav» l t d) (a : l ∨ d) : t ∧ (l ↔ ¬d) := by
  unfold tav at *
  grind

theorem ambiguous : tav «rav» True True False ∧ tav «rav» False True True ∧ ¬tav «rav» True False False := by
  unfold tav at *
  grind

end Talmud.TavReadings
