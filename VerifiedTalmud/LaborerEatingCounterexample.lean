import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 92a:11-13. The wage comparison fails to distinguish ownership from a personal entitlement, while directing the food to family can.
MODEL: Track proposed grounds for eating above wages and transferability. Use sixths of a dinar for the example and allow an express grant to override the proposed wage cap.
-/
namespace Talmud.LaborerEatingCounterexample
open Catalog

def test (o g t : Prop) (s c : Nat) := (c≤s ∨ g) ∧ (t → o)

theorem criterion (o g : Prop) :
    test o g False 1 6 ↔ g := by
  simp [test] at * <;> grind

theorem boundary (g s : Prop) (x y : Nat) :
    test True g s x y ∧ ¬test False g s x y ↔ s ∧ (y≤x ∨ g) := by
  simp [test] at * <;> grind

end Talmud.LaborerEatingCounterexample
