import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 3:1:10. The passage orders a neighbor’s room, another room, a partition and finally turning to the wall.
MODEL: Compare the availability of the three prior remedies to the last resort, coding the places in stated order.
-/
namespace Talmud.MournerMealFallback
open Catalog

def test (n r p : Prop) (x : Nat) := (n ∧ x=1) ∨ (¬n ∧ r ∧ x=2) ∨ (¬n ∧ ¬r ∧ p ∧ x=3) ∨ (¬n ∧ ¬r ∧ ¬p ∧ x=4)

theorem criterion (n r p : Prop) (x y : Nat) (h : test n r p x) (k : test n r p y) :
    x=y ∧ 1≤x ∧ x≤4 := by
  simp [test] at * <;> grind

theorem boundary (n r : Prop) (x : Nat) (h : test n r False x) :
    (test n r True x ↔ n ∨ r) := by
  simp [test] at * <;> grind

end Talmud.MournerMealFallback
