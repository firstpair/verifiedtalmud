import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 23a:8-11. Abaye challenges Rava’s inclusive reading of eating with a separate drinking oath. Rava responds by reversing their order.
MODEL: Compare the two orderings in this exchange before further objections, assuming one violation of each activity.
-/
namespace Talmud.DrinkingOrder
open Catalog

def test (v : Person) (drinkFirst : Bool) := if v=«rava» ∧ drinkFirst=true then 2 else 1

theorem order (f : Bool) :
    test «rava» f>test «abaye» f ↔ f=true := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem accounting (n d : Nat) (h : d≤n) :
    2*d+(n-d)*test «rava» false=n+d ∧ (n+d=2*n ↔ d=n) := by
  simp [test]; omega

end Talmud.DrinkingOrder
