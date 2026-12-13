import VerifiedTalmud.Catalog

namespace Talmud.MourningCutoffs
open Catalog
set_option autoImplicit false

def minimum (p : Person) (d : Nat) (h : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ (0<d ∨ h)) ∨ (p=«rava» ∧ 3≤d)

theorem gap (d : Nat) (h : Prop) : (minimum «rabbi-yochanan-b-napacha» d h ∧ ¬minimum «rava» d h) ↔ d<3 ∧ (0<d ∨ h) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rava» := by decide
  unfold minimum at *
  grind

theorem partialDay (d : Nat) : (¬minimum «rabbi-yochanan-b-napacha» d False ∧ minimum «rabbi-yochanan-b-napacha» d True) ↔ d=0 := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rava» := by decide
  unfold minimum at *
  grind

end Talmud.MourningCutoffs
