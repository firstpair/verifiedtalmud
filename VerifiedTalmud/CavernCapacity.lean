import VerifiedTalmud.Catalog

namespace Talmud.CavernCapacity
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 6:4:1.
MODELING: Count niches for independent complete courtyards with adequate rock. Compare only cavity floor area and counts, excluding passage or courtyard space. No geometric feasibility claim follows from this count. -/

def standard (n : Nat) := n * 2 * (3+3+2)
def capacity (p : Person) (n : Nat) :=
  if p = «shimon-bar-yochai» then n * 4 * (4+4+3+1+1) else 0

theorem gain (n : Nat) :
    capacity «shimon-bar-yochai» n = standard n + 36*n := by
  simp [capacity,standard]
  <;> omega

theorem floorDensity (n : Nat) (h : 0 < n) :
    capacity «shimon-bar-yochai» n < standard (4*n) ∧
      (n*4)*(6*8) = (4*n*2)*(4*6) := by
  simp [capacity,standard]
  <;> omega

theorem equalCapacity (s a : Nat) :
    capacity «shimon-bar-yochai» s = standard a ↔
      ∃ k : Nat, s = 4*k ∧ a = 13*k := by
  simp only [capacity,standard,eq_self,ite_true]
  constructor
  · intro h
    exact ⟨s / 4, by omega, by omega⟩
  · rintro ⟨_,_,_⟩
    omega

end Talmud.CavernCapacity
