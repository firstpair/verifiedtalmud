import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 8b:7. Kahana bar Malkiyu in both transmission variants, opposed by Rava. See 8b:10 for the additional restriction to a diagonal no longer than ten.
MODEL: Positive offset, perpendicular sides, integral cubits. Compare squared lengths. No identification of Kahana with Rav's teacher required.
-/
namespace Talmud.ObliqueBeam
open Catalog

def diagonal (v : Person) (w offset : Nat) :=
  v = «rav-kahana-b-malkiyu» ∧ 0 < offset ∧ offset < 4 ∧ w*w + offset*offset ≤ 100

theorem width (w d : Nat) (h : 0 < d) (k : d < 4) :
    diagonal «rav-kahana-b-malkiyu» w d ↔ w ≤ 9 := by
  simp only [diagonal, eq_self, true_and]
  constructor
  · intro a
    by_cases ok : w ≤ 9
    · exact ok
    have a₁ : 10*10 ≤ w*w := Nat.mul_le_mul (by omega) (by omega)
    have a₂ : 1*1 ≤ d*d := Nat.mul_le_mul h h
    omega
  · intro a
    have a₁ := Nat.mul_le_mul a a
    have a₂ : d*d ≤ 3*3 := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem dispute (w d : Nat) :
    (diagonal «rav-kahana-b-malkiyu» w d ∧ ¬ diagonal «rava» w d) ↔
    w ≤ 9 ∧ 1 ≤ d ∧ d ≤ 3 := by
  by_cases h : 0 < d ∧ d < 4
  · rw [width w d h.1 h.2]
    simp [diagonal, «rava», «rav-kahana-b-malkiyu»]
    omega
  · unfold diagonal
    omega

theorem separateBounds :
    (9*9 + 4*4 ≤ 100 ∧ ¬ diagonal «rav-kahana-b-malkiyu» 9 4) ∧
    (1 < 4 ∧ ¬ diagonal «rav-kahana-b-malkiyu» 10 1) := by
  simp [diagonal]

end Talmud.ObliqueBeam
