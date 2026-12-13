import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 35a:4-5. The Mishnah distinguishes removal of teruma for first tithe from redemption of second tithe and consecrated property.
MODEL: For otherwise eligible matza let f select first tithe and the other branch the redemption cases. Count only the corresponding condition. Exclude the separate thanksgiving and nazirite clauses.
-/
namespace Talmud.MatzahPrerequisiteContrast
open Catalog

def test (f t r : Prop) := (f ∧ t) ∨ (¬f ∧ r)

theorem criterion (t r : Prop) :
    (test True t r ↔ test False t r) ↔ (t ↔ r) := by
  simp [test] at * <;> grind

theorem boundary (f t r : Prop) (h : test f t r) :
    test (¬f) r t ∧ ¬test f (¬t) (¬r) := by
  simp [test] at * <;> grind

end Talmud.MatzahPrerequisiteContrast
