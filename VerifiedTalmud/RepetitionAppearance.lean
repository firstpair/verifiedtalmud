import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 86b:13. Rav Huna’s apparent permission after repetition is corrected to the appearance of permission.
MODEL: Compare perceived and real permission for a standing prohibition. Count only repetitions of the same offense.
-/
namespace Talmud.RepetitionAppearance
open Catalog

def test (v : Person) (appearance : Prop) (prior added : Nat) := v=«rav-huna» ∧ appearance ∧ 2≤prior+added

theorem criterion (p a : Nat) :
    test «rav-huna» True p a ∧ ¬test «rav-huna» False p a ↔ 2≤p+a := by
  simp [test] at * <;> grind

theorem boundary (p a : Nat) :
    test «rav-huna» True p (a+1) ∧ ¬test «rav-huna» True p a ↔ p+a=1 := by
  simp [test] at * <;> grind

end Talmud.RepetitionAppearance
