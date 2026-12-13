import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 22a:9. Meir distinguishes Mishnah from Gemara. Alternate reports allow both or neither.
MODEL: Test complete sessions by the genres they include. Empty sessions involve no prohibited act.
-/
namespace Talmud.ImpureStudyVariants
open Catalog

def test (v : Person) (allowAll forbidAll mishnah gemara : Prop) := v=«rabbi-meir» ∧ (allowAll ∨ ¬gemara ∧ (¬forbidAll ∨ ¬mishnah))

theorem criterion (m g : Prop) :
    test «rabbi-meir» False False m g ∧ ¬test «rabbi-meir» False True m g ↔ m ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (m g : Prop) :
    (test «rabbi-meir» True False m g ↔ test «rabbi-meir» False False m g) ↔ ¬g := by
  simp [test] at * <;> grind

end Talmud.ImpureStudyVariants
