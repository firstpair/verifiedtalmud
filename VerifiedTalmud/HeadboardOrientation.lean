import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 3:5:16. Rabbi Abbahu’s reported qualification puts the cases above and straps below at the headboard.
MODEL: Compare vertical positions and keep the location condition independent. This models hanging alone.
-/
namespace Talmud.HeadboardOrientation
open Catalog

def test (v : Person) (h : Prop) (c s : Nat) := v=«rabbi-abahu» ∧ (h ∧ s<c)

theorem criterion (h : Prop) (c s d : Nat) (q : test «rabbi-abahu» h c s) :
    test «rabbi-abahu» h c (s+d) ↔ d<c-s := by
  simp [test] at * <;> grind

theorem boundary (h : Prop) (c s d : Nat) :
    test «rabbi-abahu» h (c+d) (s+d) ∧ ¬test «rabbi-abahu» h (s+d) (c+d) ↔ h ∧ s<c := by
  simp [test] at * <;> grind

end Talmud.HeadboardOrientation
