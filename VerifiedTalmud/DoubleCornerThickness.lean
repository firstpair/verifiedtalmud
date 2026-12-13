import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 2:1:5. The conclusion measures both the split and hollow stone from the inside.
MODEL: The speaker is Rabbi Yose without a secure patronymic. Model the two outer lengths less the respective thicknesses in handbreadths.
-/
namespace Talmud.DoubleCornerThickness
open Catalog

def test (a b x y : Nat) := 6≤a-x ∧ 6≤b-y

theorem criterion (a b x y : Nat) :
    test a b x y ↔ x+6≤a ∧ y+6≤b := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Nat) (h : a+b=x+y+12) :
    test a b x y ↔ a=x+6 ∧ b=y+6 := by
  simp [test] at * <;> grind

end Talmud.DoubleCornerThickness
