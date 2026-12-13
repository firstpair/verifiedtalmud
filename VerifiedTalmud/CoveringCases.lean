import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 85a:7-8. Rabbi Meir requires covering in the listed cases of valid performance with an unfit result. The next group is exempt.
MODEL: Restrict to the two listed groups and count positive findings by category. No extension to unrelated cases.
-/
namespace Talmud.CoveringCases
open Catalog

def test (v : Person) (completed defective : Nat) := v=«rabbi-meir» ∧ completed>0 ∧ defective+completed>0

theorem separation (a b c : Nat) (h : a+b=c) :
    test «rabbi-meir» a b ↔ b<c := by
  simp [test] at * <;> omega

theorem merge (a b c d : Nat) :
    test «rabbi-meir» (a+c) (b+d) ↔ test «rabbi-meir» a b ∨ test «rabbi-meir» c d := by
  simp [test] at * <;> omega

end Talmud.CoveringCases
