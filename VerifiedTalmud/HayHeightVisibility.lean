import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 79a:9-15. A visible reduction inside the house answers the objection to Rav Huna’s restriction on taking hay.
MODEL: Measure depletion in handbreadths and distinguish advance permission to remove hay from retaining a ten-handbreadth partition afterward. Count successful removal with continued separate use only.
-/
namespace Talmud.HayHeightVisibility
open Catalog

def test (v : Person) (d : Prop) (h x : Nat) := v=«rav-huna» ∧ (d ∧ x+10≤h)

theorem criterion (d : Prop) (h x : Nat) (h1 : test «rav-huna» d h x) :
    test «rav-huna» d h (x+1) ↔ h-x>10 := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (h x y : Nat) :
    test «rav-huna» d h (x+y) ↔ test «rav-huna» d h x ∧ test «rav-huna» d (h-x) y := by
  simp [test] at * <;> grind

end Talmud.HayHeightVisibility
