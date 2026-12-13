import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 105a:13. Rav Pappa comments on the parable of rivals cooperating under a common threat.
MODEL: Compare the two parties’ avoided losses and individual costs as a hypothetical incentive model. No numerical payoffs are in the text.
-/
namespace Talmud.CooperationParable
open Catalog

def test (v : Person) (gainA gainB costA costB : Nat) := v=«rav-pappa» ∧ costA<gainA ∧ costB<gainB

theorem criterion (a b c d : Nat) (h : test «rav-pappa» a b c d) :
    c+d+2≤a+b := by
  simp [test] at * <;> grind

theorem boundary :
    ∀ n : Nat, ¬test «rav-pappa» (n+3) 0 1 0 ∧ 1+n<n+3 := by
  intro n
  simp [test] <;> omega

end Talmud.CooperationParable
