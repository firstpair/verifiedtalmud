import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 3b:13. Rabbi Yonatan attaches consequences to both an individual mitzva and an individual transgression.
MODEL: Model independent antecedents only, with no cancellation or promise about final judgment.
-/
namespace Talmud.ParallelDeeds
open Catalog

def test (v : Person) (good bad : Nat) := v=«rabbi-yonatan» ∧ 0<good ∧ 0<bad

theorem balance (n : Nat) :
    test «rabbi-yonatan» n n ↔ 0<n := by
  simp [test] at * <;> omega

theorem split (a b c d : Nat) (h : ¬test «rabbi-yonatan» a b) (k : ¬test «rabbi-yonatan» c d) :
    test «rabbi-yonatan» (a+c) (b+d) ↔ 0<a ∧ 0<d ∨ 0<b ∧ 0<c := by
  simp [test] at * <;> omega

end Talmud.ParallelDeeds
