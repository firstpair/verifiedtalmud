import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 88b:7-8. Rabbi Zeira cites gold dust and the adjacent ash discussion distinguishes qualified language from plain earth.
MODEL: Test the lexical evidence for including a material, without attributing a school’s response to Rabbi Zeira. The flag allows qualified biblical usage to count.
-/
namespace Talmud.QualifiedEarthUsage
open Catalog

def test (v : Person) (u q b : Prop) := v=«rav-zera» ∧ (u ∨ q ∧ b)

theorem criterion (u q : Prop) :
    test «rav-zera» u q True ∧ ¬test «rav-zera» u q False ↔ q ∧ ¬u := by
  simp [test] at * <;> grind

theorem boundary (u q b : Prop) (h : test «rav-zera» u q b) :
    test «rav-zera» u False b ↔ test «rav-zera» u q (¬b) := by
  simp [test] at * <;> grind

end Talmud.QualifiedEarthUsage
