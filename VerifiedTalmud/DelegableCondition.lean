import VerifiedTalmud.Catalog

namespace Talmud.DelegableCondition
open Catalog
set_option autoImplicit false

def conditions (a e v : Prop) := (v ↔ a ∨ e)

theorem exception (a e v : Prop) (h : conditions a e v) (k : ¬a) : (v ↔ e) ∧ (¬e → ¬v) := by
  unfold conditions at *
  grind

theorem waiver (a e : Prop) : (conditions a e False ∧ ¬conditions a True False) ↔ ¬a ∧ ¬e := by
  unfold conditions at *
  grind

end Talmud.DelegableCondition
