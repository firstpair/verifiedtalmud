import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 4:1:2. Rabbi Yehoshua ben Levi measures the response interval by a greeting. The discussion allows successive links.
MODEL: Give each of two successive responses the same nonnegative allowance and contrast with a single original deadline.
-/
namespace Talmud.GreetingChainWindow
open Catalog

def test (v : Person) (g x y : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (x≤g ∧ y≤g)

theorem criterion (g x y : Nat) (h : test «rabbi-yehoshua-b-levi» g x y) :
    x+y≤2*g ∧ (x+y=2*g ↔ x=g ∧ y=g) := by
  simp [test] at * <;> grind

theorem boundary (g x y : Nat) (h : test «rabbi-yehoshua-b-levi» g x y) :
    g<x+y ↔ g-x<y := by
  simp [test] at * <;> grind

end Talmud.GreetingChainWindow
