import VerifiedTalmud.Catalog

namespace Talmud.BrineRatio
open Catalog
set_option autoImplicit false

def ratio (p : Person) (q n : Nat) := p=«rabbi-abahu» ∧ (0<q ∧ n=2*24*4*q)

theorem estimate (q n : Nat) (x : ratio «rabbi-abahu» q n) : n=192*q ∧ n<200*q ∧ 200*q-n=8*q := by
  unfold ratio at *
  grind

theorem supplement (q n z : Nat) (h : ratio «rabbi-abahu» q n) : (200*q≤n+z ↔ 8*q≤z) ∧ ¬(200*q≤n+q) := by
  unfold ratio at *
  grind

end Talmud.BrineRatio
