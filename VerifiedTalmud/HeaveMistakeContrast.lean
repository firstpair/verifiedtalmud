import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 2:1:16. The ruling taught in Rabbi Yose’s name covers error and deliberate separation while the question distinguishes two mistakes.
MODEL: Let p mean knowing the impurity, l knowing the restriction. Track whether the text’s validity for errors alone covers a case or its deliberate branch is needed. This does not grant prior permission.
-/
namespace Talmud.HeaveMistakeContrast
open Catalog

def test (v : Person) (d p l : Prop) := v=«rabbi-yose-b-chalafta» ∧ (¬p ∨ p ∧ ¬l ∨ d ∧ p ∧ l)

theorem criterion (p l : Prop) :
    test «rabbi-yose-b-chalafta» True p l ∧ ¬test «rabbi-yose-b-chalafta» False p l ↔ p ∧ l := by
  simp [test] at * <;> grind

theorem boundary (d p : Prop) :
    test «rabbi-yose-b-chalafta» d p False ∧ ¬test «rabbi-yose-b-chalafta» d p True ↔ p ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.HeaveMistakeContrast
