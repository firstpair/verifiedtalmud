import VerifiedTalmud.Catalog

namespace Talmud.FourthFigure
open Catalog
set_option autoImplicit false

/- Reconstruct the exposition that takes "fourth" as following
   the three named servants. Keep their individual order unspecified. -/
def order (observer member : Person) (position messenger : Nat) :=
  observer = «nebuchadnezzar» ∧ member = «abed-nego» ∧
  1 ≤ position ∧ position ≤ 3 ∧ messenger = 4

theorem consequence (p m : Nat) (h : order «nebuchadnezzar» «abed-nego» p m) :
    p < m ∧ m - p ≤ 3 ∧ m ≠ 1 := by
  have := h.2.2
  omega

theorem exact_distance (k : Nat) :
    (∃ p m, order «nebuchadnezzar» «abed-nego» p m ∧ m-p = k) ↔
    1 ≤ k ∧ k ≤ 3 := by
  constructor
  · rintro ⟨p,m,h,e⟩
    have := h.2.2
    omega
  · intro h
    exact ⟨4-k,4,⟨rfl,rfl,by omega⟩,by omega⟩

theorem count_alone :
    ∃ p m : Nat, 1 ≤ p ∧ p ≤ 4 ∧ 1 ≤ m ∧ m ≤ 4 ∧ p ≠ m ∧
      m < p ∧ ¬order «nebuchadnezzar» «abed-nego» p m := by
  exact ⟨2,1,by decide,by decide,by decide,by decide,by decide,by decide,
    fun h => by have := h.2.2.2.2; omega⟩

end Talmud.FourthFigure
