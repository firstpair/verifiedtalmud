import VerifiedTalmud.Catalog

namespace Talmud.MelonThreshold
open Catalog
set_option autoImplicit false

def clearance (p : Person) (d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (8≤d)

theorem gap (d : Nat) : (clearance «rabbi-yochanan-b-napacha» d ∧ ¬12≤d) ↔ 8≤d ∧ d≤11 := by
  unfold clearance at *
  grind

theorem remedy (d k : Nat) (h : clearance «rabbi-yochanan-b-napacha» d) : (12≤d+k ↔ 12-d≤k) ∧ 12-d≤4 := by
  unfold clearance at *
  grind

end Talmud.MelonThreshold
