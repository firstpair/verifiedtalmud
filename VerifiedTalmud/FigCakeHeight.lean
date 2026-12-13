import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 6:2:4. Rabbi Yohanan’s explanation uses a soft cake adhering to a wall.
MODEL: Fix the horizontal requirement. Compare the below-ten ground treatment to the above-ten air analogy only when the cake stays put, leaving equality open.
-/
namespace Talmud.FigCakeHeight
open Catalog

def test (v : Person) (a : Prop) (h : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (a ∧ h<10)

theorem criterion (a : Prop) (h k : Nat) (q : test «rabbi-yochanan-b-napacha» a h) :
    test «rabbi-yochanan-b-napacha» a (h+k) ↔ k<10-h := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) (h : Nat) (q : a) :
    ¬test «rabbi-yochanan-b-napacha» a h ∧ ¬(10<h) ↔ h=10 := by
  simp [test] at * <;> grind

end Talmud.FigCakeHeight
