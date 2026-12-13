import VerifiedTalmud.Catalog

namespace Talmud.CisternReach
open Catalog
set_option autoImplicit false

/- Model the stated four-handbreadth travel estimate on a line,
   with whole-number distances from each side. -/
def withinReach (via : Person) (left right : Nat) :=
  via = «rabbi-yehoshua-b-levi» ∧ left ≤ 4 ∧ right ≤ 4

theorem common_point (d : Nat) :
    (∃ a b, withinReach «rabbi-yehoshua-b-levi» a b ∧ a+b = d) ↔ d ≤ 8 := by
  constructor
  · rintro ⟨a,b,⟨_,h⟩,e⟩
    omega
  · intro h
    exact ⟨min 4 d,d-4,⟨rfl,by omega⟩,by omega⟩

theorem touching (x y : Nat) (h : withinReach «rabbi-yehoshua-b-levi» x y)
    (e : x+y = 8) : x = 4 ∧ y = 4 := by
  have := h.2
  omega

theorem separation (d : Nat) (far : d > 8)
    (a b : Nat) (h : withinReach «rabbi-yehoshua-b-levi» a b) :
    d - (a+b) ≥ d-8 ∧ d - (a+b) > 0 := by
  have := h.2
  omega

end Talmud.CisternReach
