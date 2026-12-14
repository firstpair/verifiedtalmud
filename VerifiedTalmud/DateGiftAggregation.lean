import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 2:1:1. The wording of the gift and immediate consumption govern combining two dates.
MODEL: Use nonnegative values in common subunits with threshold p. Require individual sufficiency for repeated formulas or consumption, combined sufficiency otherwise.
-/
namespace Talmud.DateGiftAggregation
open Catalog

def test (r e : Prop) (x y p : Nat) := p≤max x y ∨ ¬r ∧ ¬e ∧ p≤x+y

theorem criterion (x y p : Nat) :
    test False False x y p ∧ ¬test True False x y p ↔ x<p ∧ y<p ∧ p≤x+y := by
  simp [test] at * <;> grind

theorem boundary (r : Prop) (x y p : Nat) :
    test r True x y p ↔ test True False x y p := by
  simp [test] at * <;> grind

end Talmud.DateGiftAggregation
