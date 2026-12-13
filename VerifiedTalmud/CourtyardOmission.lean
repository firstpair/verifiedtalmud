import VerifiedTalmud.Catalog

namespace Talmud.CourtyardOmission
open Catalog
set_option autoImplicit false

def carry (e a : Prop) := (e ∨ a)

theorem omission (e a : Prop) : (carry e a ∧ ¬a) ↔ e ∧ ¬a := by
  unfold carry at *
  grind

theorem asymmetry (e a : Prop) : (carry e a ∧ ¬e) ↔ a ∧ ¬e := by
  unfold carry at *
  grind

end Talmud.CourtyardOmission
