import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 112a:18. Rabbi Yishmael requires an original town square and Rabbi Akiva accepts one newly made.
MODEL: Consider only this spatial qualification, with the original square retained when present. The second flag records actual provision, not just possibility.
-/
namespace Talmud.ExistingSquareDispute
open Catalog

def test (v : Person) (o n : Prop) := v=«rabbi-yishmael-b-elisha» ∧ o ∨ v=«rabbi-akiva» ∧ (o ∨ n)

theorem criterion (o n : Prop) :
    test «rabbi-akiva» o n ∧ ¬test «rabbi-yishmael-b-elisha» o n ↔ ¬o ∧ n := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (o n : Prop) :
    (test «rabbi-akiva» o n ∧ test «rabbi-akiva» o (¬n)) ↔ test «rabbi-yishmael-b-elisha» o n := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.ExistingSquareDispute
