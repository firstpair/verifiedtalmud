import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 6:5:4. Jacob the Armenian reports a resolution by comparing the questioned gift with an express bequest to a daughter.
MODEL: Test the inference only on the assumptions that the cited bequest took effect by the exceptional gift rule and the same circumstances obtain. No general law of gifts is asserted.
-/
namespace Talmud.BonnetGiftInference
open Catalog

def test (v : Person) (effective ordinary parallel applies : Prop) := v=«rebbi-jacob-the-armenian» ∧ (effective → ordinary ∨ applies) ∧ (applies → parallel)

theorem criterion (e o p a : Prop) (h : test «rebbi-jacob-the-armenian» e o p a) (k : e) (x : ¬o) :
    p ∧ a := by
  simp [test] at * <;> grind

theorem boundary (e o p a : Prop) (h : test «rebbi-jacob-the-armenian» e o p a) (x : ¬p) :
    (e → o) ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.BonnetGiftInference
