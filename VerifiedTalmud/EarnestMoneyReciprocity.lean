import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 48b:7. Rabbi Yose enforces both forfeiture and double return on withdrawal.
MODEL: For one withdrawal track the amount returned to the depositor, counting the principal within double repayment.
-/
namespace Talmud.EarnestMoneyReciprocity
open Catalog

def test (v : Person) (d : Prop) (a t : Nat) := v=«rabbi-yose-b-chalafta» ∧ ((d ∧ t=0 ∨ ¬d ∧ t=a+a))

theorem criterion (a t x : Nat) (h : test «rabbi-yose-b-chalafta» True a t) (k : test «rabbi-yose-b-chalafta» False a x) :
    a-t=x-a ∧ x+t=2*a := by
  simp [test] at * <;> grind

theorem boundary (a t : Nat) :
    test «rabbi-yose-b-chalafta» True a t ∧ test «rabbi-yose-b-chalafta» False a t ↔ a=0 ∧ t=0 := by
  simp [test] at * <;> grind

end Talmud.EarnestMoneyReciprocity
