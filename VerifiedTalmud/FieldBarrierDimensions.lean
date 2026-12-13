import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:6:1. The ten-handbreadth screen is distinguished from a trench or rock also requiring width.
MODEL: Compare the necessary dimensions alone. Read the vertical dimension as depth for a trench and height otherwise.
-/
namespace Talmud.FieldBarrierDimensions
open Catalog

def test (d : Prop) (x y : Nat) := 10≤x ∧ (d → 4≤y)

theorem criterion (x y : Nat) :
    test False x y ∧ ¬test True x y ↔ 10≤x ∧ y<4 := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) :
    test True (x+k) (y+k) ↔ 10-x≤k ∧ 4-y≤k := by
  simp [test] at * <;> grind

end Talmud.FieldBarrierDimensions
