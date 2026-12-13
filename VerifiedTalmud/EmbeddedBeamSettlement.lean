import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:6:1. Rabbi Yohanan ben Gudgada testifies that the owner of the stolen beam incorporated into a building receives its value.
MODEL: Value repayment in whole units with a prior payment a and final installment b, excluding double recovery. No valuation method is supplied.
-/
namespace Talmud.EmbeddedBeamSettlement
open Catalog

def test (v : Person) (x a b : Nat) := v=«rabbi-yohanan-b-gudgada» ∧ (a+b=x)

theorem criterion (x a b : Nat) (q : test «rabbi-yohanan-b-gudgada» x a b) :
    a≤x ∧ b=x-a ∧ (b=0 ↔ a=x) := by
  simp [test] at * <;> grind

theorem boundary (x a b d : Nat) (q : test «rabbi-yohanan-b-gudgada» x a b) :
    test «rabbi-yohanan-b-gudgada» x (a+d) (b-d) ↔ d≤b := by
  simp [test] at * <;> grind

end Talmud.EmbeddedBeamSettlement
