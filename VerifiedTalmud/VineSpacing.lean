import VerifiedTalmud.Catalog

namespace Talmud.VineSpacing
open Catalog

/- SOURCE: Jerusalem Kilayim 5:2:1–2.
MODELING: Uniform integer subdivisions per cubit. Test one candidate thinning, not a general vineyard classifier. The five and six row reports are separate. Keeping every other row in a finite line, compare the two possible starts. -/

def closeRows (judge : Person) (u d : Nat) := judge = «shimon-bar-yochai» ∧ d < 4*u

theorem contrast (u d : Nat) :
    closeRows «shimon-bar-yochai» u d ∧ 4*u ≤ d+d ↔ 2*u ≤ d ∧ d < 4*u := by
  simp only [closeRows, true_and]
  omega

theorem equalBlocks (n : Nat) (h : 0 < n) :
    closeRows «shimon-bar-yochai» n (2*n) ∧
    (∀ i, i < 3 → 2*i+1 < 6 ∧ (2*i+1)*(2*n) = (2*i)*(2*n)+2*n) := by
  refine ⟨⟨rfl, by omega⟩, ?_⟩
  intro i hi
  exact ⟨by omega, Nat.succ_mul _ _⟩


def anchored (total : Nat) := ∃ steps, total = 2*steps+1

theorem endRows (total : Nat) : anchored total ↔ total % 2 = 1 := by
  constructor
  · rintro ⟨k,h⟩
    omega
  · intro e
    exact ⟨total/2,by omega⟩

theorem oddEven (u d : Nat) (h : closeRows «shimon-bar-yochai» u d) (wide : 4*u ≤ d+d) :
    anchored 5 ∧ ¬ anchored 6 ∧ 4*u ≤ 2*d ∧ d < 4*u := by
  rw [endRows,endRows]
  have := (contrast u d).mp ⟨h,wide⟩
  omega

end Talmud.VineSpacing
