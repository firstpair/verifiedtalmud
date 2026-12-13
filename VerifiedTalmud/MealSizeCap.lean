import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 30a:2. Rabbi Shimon ben Elazar permits the sick or elderly person’s meal but caps the voracious eater at the ordinary meal.
MODEL: Assume the smaller personal portion and the larger voracious portion straddle the average. Use one meal equivalent with any common scale.
-/
namespace Talmud.MealSizeCap
open Catalog

def test (v : Person) (p a m : Nat) := v=«rabbi-shimon-b-elazar» ∧ ((p≤a ∧ m=p ∨ a≤p ∧ m=a))

theorem criterion (p a m : Nat) (h : test «rabbi-shimon-b-elazar» p a m) :
    m+(p-a)=p ∧ m+(a-p)=a := by
  simp [test] at * <;> grind

theorem boundary (p a s m : Nat) (h : test «rabbi-shimon-b-elazar» p a m) (q : p<a) :
    test «rabbi-shimon-b-elazar» (p+s) a (m+s) ↔ s≤a-p := by
  simp [test] at * <;> grind

end Talmud.MealSizeCap
