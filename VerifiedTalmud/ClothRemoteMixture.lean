import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 9:1:2. Zeira’s case extends the prohibition to covering with the clean end of a large cloth whose mixed end lies on the ground.
MODEL: Assume bodily benefit and one continuous fabric. Compare the worn part alone with the whole cloth.
-/
namespace Talmud.ClothRemoteMixture
open Catalog

def test (v : Person) (whole worn mixedEnd : Prop) := v=«rav-zera» ∧ (worn ∨ whole ∧ mixedEnd)

theorem criterion (w m : Prop) :
    test «rav-zera» True w m ∧ ¬test «rav-zera» False w m ↔ ¬w ∧ m := by
  simp [test] at * <;> grind

theorem boundary (w m : Prop) :
    test «rav-zera» True w m ↔ test «rav-zera» True m w := by
  simp [test] at * <;> grind

end Talmud.ClothRemoteMixture
