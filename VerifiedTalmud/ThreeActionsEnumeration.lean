import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:1:10. The response to the objection against Rabbi Eleazar distinguishes three separate liabilities from the Sabbath grouping.
MODEL: For independent sets count each complete triple as three under the explicit division and one under the rejected analogy. Allow single acts in separate episodes.
-/
namespace Talmud.ThreeActionsEnumeration
open Catalog

def test (v : Person) (t s a b : Nat) := v=«rabbi-elazar-b-pedat» ∧ (a=3*t+s ∧ b=t+s)

theorem criterion (t s a b : Nat) (q : test «rabbi-elazar-b-pedat» t s a b) :
    a-b=2*t ∧ (a=b ↔ t=0) := by
  simp [test] at * <;> grind

theorem boundary (t s a b x y : Nat) (q : test «rabbi-elazar-b-pedat» t s a b) (h : test «rabbi-elazar-b-pedat» x y a b) :
    x=t ∧ y=s := by
  simp [test] at * <;> grind

end Talmud.ThreeActionsEnumeration
