import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 2:5:2. Samuel bar Nahman transmits the 100 by 50 courtyard calculation. The numerical expansion uses a square of side seventy and two thirds.
MODEL: Measure the side in thirds and area in ninths. Compare the actual square, not a general legal limit.
-/
namespace Talmud.CorralApproximation
open Catalog

def withinArea (report : Person) (thirds : Nat) :=
  report = «rabbi-shmuel-b-nahmani» ∧ thirds * thirds ≤ 9 * (100 * 50)

theorem maximalThirds (s : Nat) :
    withinArea «rabbi-shmuel-b-nahmani» s ↔ s ≤ 212 := by
  simp only [withinArea, eq_self, true_and]
  constructor
  · intro h
    by_cases le : s ≤ 212
    · exact le
    have bad : 213 * 213 ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro h
    have good := Nat.mul_le_mul h h
    omega

theorem exactGap (s : Nat) (a : withinArea «rabbi-shmuel-b-nahmani» s)
    (b : ¬ withinArea «rabbi-shmuel-b-nahmani» (s+1)) :
    9 * 5000 - s*s = 19*3 - 1 := by
  rw [maximalThirds] at a b
  have : s = 212 := by omega
  subst s
  decide

theorem noEquality (s : Nat) (h : withinArea «rabbi-shmuel-b-nahmani» s) :
    s*s + 56 ≤ 9*5000 := by
  rw [maximalThirds] at h
  have good := Nat.mul_le_mul h h
  omega

end Talmud.CorralApproximation
