import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 5:1:6. Rabbi Shimon’s all-or-nothing approach prompts a two-branch objection.
MODEL: Test whether anything remains when acquisition by the first act suffices and a second act would otherwise complete it.
-/
namespace Talmud.MaamarExhaustiveBranches
open Catalog

def test (v : Person) (m s : Prop) := v=«shimon-bar-yochai» ∧ (m ∨ (¬m ∧ s))

theorem criterion (m s : Prop) :
    ¬test «shimon-bar-yochai» m s ↔ ¬m ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) :
    test «shimon-bar-yochai» True s ∧ test «shimon-bar-yochai» False s ↔ s := by
  simp [test] at * <;> grind

end Talmud.MaamarExhaustiveBranches
