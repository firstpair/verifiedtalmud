import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 51b:6. Rabbi Shimon considers the two possible legal classifications of two equivalent acts.
MODEL: Assume a first effective act precludes a later one and that equivalent cases receive equal intrinsic status. Analyze only the form of the dilemma.
-/
namespace Talmud.SecondEffect
open Catalog

def test (v : Person) (first second : Prop) := v=«shimon-bar-yochai» ∧ second ∧ ¬first

theorem excluded (a b : Prop) (h : a ↔ b) :
    ¬test «shimon-bar-yochai» a b := by
  simp [test] at * <;> grind

theorem minimal (a b : Prop) :
    ¬test «shimon-bar-yochai» a b ↔ (b → a) := by
  simp [test] at * <;> grind

end Talmud.SecondEffect
