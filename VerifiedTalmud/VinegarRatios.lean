import VerifiedTalmud.Catalog

namespace Talmud.VinegarRatios
open Catalog
set_option autoImplicit false

/- Formal comparison of reported volume ratios only. -/
def measure (p : Person) (part liquid : Nat) :=
  p = «rav-achai» ∧ 50*part ≤ liquid

theorem interval (a v : Nat) :
    measure «rav-achai» a v ∧ ¬60*a ≤ v ↔ 50*a ≤ v ∧ v < 60*a := by
  simp [measure]

theorem offsets (a k : Nat) :
    measure «rav-achai» a (50*a+k) ∧ 50*a+k < 60*a ↔ k < 10*a := by
  simp [measure]
  omega

theorem larger_requirement (a v : Nat) (h : measure «rav-achai» a v) :
    60*a-v ≤ 10*a ∧ (60*a-v = 10*a ↔ v = 50*a ∨ a = 0) := by
  have := h.2
  omega

end Talmud.VinegarRatios
