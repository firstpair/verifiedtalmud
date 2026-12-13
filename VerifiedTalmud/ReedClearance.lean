import VerifiedTalmud.Catalog

namespace Talmud.ReedClearance
open Catalog
set_option autoImplicit false

def clearance (p : Person) (hand left : Nat) :=
  p = «rabbi-akiva» ∨ hand≤left

theorem discrepancy (h x : Nat) :
    clearance «rabbi-akiva» h x ∧ ¬clearance «rabbi-yose-hagelili» h x ↔ x<h := by
  simp [clearance,show «rabbi-yose-hagelili» ≠ «rabbi-akiva» by decide]

theorem joint (h x y : Nat) :
    clearance «rabbi-yose-hagelili» h (min x y) ↔
    clearance «rabbi-yose-hagelili» h x ∧ clearance «rabbi-yose-hagelili» h y := by
  simp [clearance,show «rabbi-yose-hagelili» ≠ «rabbi-akiva» by decide]
  omega

end Talmud.ReedClearance
