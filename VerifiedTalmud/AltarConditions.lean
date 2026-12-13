import VerifiedTalmud.Catalog

namespace Talmud.AltarConditions
open Catalog
set_option autoImplicit false

def conditions (p : Person) (t c s : Prop) := (p=«rav» ∧ t ∧ c) ∨ (p=«abaye» ∧ t ∧ c ∧ s)

theorem extra (t c s : Prop) : (conditions «rav» t c s ∧ ¬conditions «abaye» t c s) ↔ t ∧ c ∧ ¬s := by
  have distinct : «rav» ≠ «abaye» := by decide
  unfold conditions at *
  grind

theorem joab (t c : Prop) (h : ¬t ∨ ¬c) : ¬conditions «rav» t c True ∧ ¬conditions «abaye» t c True := by
  have distinct : «rav» ≠ «abaye» := by decide
  unfold conditions at *
  grind

end Talmud.AltarConditions
