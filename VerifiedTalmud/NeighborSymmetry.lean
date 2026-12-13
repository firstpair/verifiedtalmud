import VerifiedTalmud.Catalog

namespace Talmud.NeighborSymmetry
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (n b x y : Prop) := p=«rabbi-abahu» ∧ ((x ↔ n ∧ ¬b) ∧ (y ↔ n ∨ b))

theorem asymmetric (n b x y : Prop) (h : exceptional «rabbi-abahu» n b x y) : (¬x ∧ y) ↔ b := by
  unfold exceptional at *
  grind

theorem underdetermined (x y : Prop) : (exceptional «rabbi-abahu» True True x y ∧ exceptional «rabbi-abahu» False True x y) ↔ ¬x ∧ y := by
  unfold exceptional at *
  grind

end Talmud.NeighborSymmetry
