import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 6:1:7. The Hebrew transmission in Rav Yosef’s name requires equal courtroom treatment. English reads Rebbi Yose.
MODEL: Test equal standing and equal opportunity to speak. Use the Hebrew attribution despite the translation variant.
-/
namespace Talmud.SymmetricHearing
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rav-yosef-b-chiyya» ∧ ((a ↔ b) ∧ (c ↔ d))

theorem criterion (a b c d : Prop) :
    test «rav-yosef-b-chiyya» a b c d ↔ test «rav-yosef-b-chiyya» b a d c := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rav-yosef-b-chiyya» a b c d) :
    ¬test «rav-yosef-b-chiyya» (¬a) b c d ∧ test «rav-yosef-b-chiyya» (¬a) (¬b) c d := by
  simp [test] at * <;> grind

end Talmud.SymmetricHearing
