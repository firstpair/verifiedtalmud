import VerifiedTalmud.Catalog

namespace Talmud.StoredAllowances
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 3:5:1–3.
MODELING: First compare whole kor at one fixed elapsed period and one common allowed loss per kor. For wine suppose a quantity of thirty equal units times an integer. Exclude the unresolved threshold for a large grain deposit. -/

def oneKor (p : Person) (amount rate loss : Nat) :=
  p = «rabbi-yohanan-b-nuri» ∧ 1 ≤ amount ∧ loss = rate

theorem equality (n r l : Nat) (h : oneKor «rabbi-yohanan-b-nuri» n r l) :
    n*r = l ↔ n = 1 ∨ r = 0 := by
  rw [h.2.2]
  constructor
  · intro e
    by_cases hr : r=0
    · exact Or.inr hr
    · left
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (by simpa using e)
  · rintro (rfl|rfl) <;> simp

theorem extraLot (n r l : Nat) (h : oneKor «rabbi-yohanan-b-nuri» (n+1) r l) :
    (n+1)*r - l = n*r := by
  rw [h.2.2,Nat.succ_mul]
  omega

def wine (p : Person) (volume debit : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ 5*debit = volume

theorem wineGap (n j a : Nat) (h : wine «rabbi-yehudah-b-ilai» (30*n) j)
    (sixth : 6*a = 30*n) :
    j = a + n ∧ (j = a ↔ n = 0) := by
  unfold wine at h
  omega

end Talmud.StoredAllowances
