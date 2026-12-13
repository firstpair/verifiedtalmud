import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 11:3:4. Rabbi Ila cites Rabbi Yishmael against requiring the elder’s own action after a practical instruction.
MODEL: Compare a personal-action requirement with its removal for operative instructions only, keeping theoretical teaching separate.
-/
namespace Talmud.InstructionForPractice
open Catalog

def test (v : Person) (i p a : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (i ∧ (¬p ∨ a))

theorem criterion (i a : Prop) :
    test «rabbi-yishmael-b-elisha» i False a ∧ ¬test «rabbi-yishmael-b-elisha» i True a ↔ i ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (i p : Prop) :
    test «rabbi-yishmael-b-elisha» i p True ∧ ¬test «rabbi-yishmael-b-elisha» i p False ↔ i ∧ p := by
  simp [test] at * <;> grind

end Talmud.InstructionForPractice
