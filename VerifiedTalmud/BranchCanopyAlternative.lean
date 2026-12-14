import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 27b:22-23. Rabbi Shimon’s plumb-line rule reflects a concern about overhanging cover.
MODEL: Separate cover from the rejected crow hypothesis. An effective deterrent addresses only the latter. Model residual concern if either remains.
-/
namespace Talmud.BranchCanopyAlternative
open Catalog

def test (v : Person) (o c d : Prop) := v=«shimon-bar-yochai» ∧ (o ∨ (c ∧ ¬d))

theorem criterion (o c : Prop) :
    test «shimon-bar-yochai» o c False ∧ ¬test «shimon-bar-yochai» o c True ↔ c ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (o c d : Prop) (h : test «shimon-bar-yochai» o c d) (p : d) :
    test «shimon-bar-yochai» o (¬c) d ∧ ¬test «shimon-bar-yochai» False c d := by
  simp [test] at * <;> grind

end Talmud.BranchCanopyAlternative
