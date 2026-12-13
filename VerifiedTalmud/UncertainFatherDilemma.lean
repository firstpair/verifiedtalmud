import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 100b:13-14. The divorce hypothesis is challenged by considering the two possible fathers separately.
MODEL: Assume precisely one father. Under the divorce hypothesis, descent from the second removes the priestly bar. Compare the stated grounds for attending each burial, without claiming this hypothesis is accepted.
-/
namespace Talmud.UncertainFatherDilemma
open Catalog

def test (first target : Prop) := (first ↔ target) ∨ ¬first

theorem criterion (f : Prop) :
    test f True ∧ (test f False ↔ ¬f) := by
  simp [test] at * <;> grind

theorem boundary (t : Prop) :
    test True t ∧ test False t ↔ t := by
  simp [test] at * <;> grind

end Talmud.UncertainFatherDilemma
