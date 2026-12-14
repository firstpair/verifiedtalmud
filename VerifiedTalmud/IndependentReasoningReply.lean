import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 69b:8-9. Rabbi Yose may state his own rationale rather than reply to Rabbi Shimon.
MODEL: With other interlocutors excluded in the question, model the remaining explanatory disjunction without treating either as established.
-/
namespace Talmud.IndependentReasoningReply
open Catalog

def test (v w : Person) (s r : Prop) := v=«rabbi-yose-b-chalafta» ∧ w=«shimon-bar-yochai» ∧ (s ∨ r)

theorem criterion (s r : Prop) (q : test «rabbi-yose-b-chalafta» «shimon-bar-yochai» s r) :
    (¬test «rabbi-yose-b-chalafta» «shimon-bar-yochai» False r ↔ ¬r) ∧ (¬r → s) := by
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (r : Prop) :
    test «rabbi-yose-b-chalafta» «shimon-bar-yochai» True r ∧ test «rabbi-yose-b-chalafta» «shimon-bar-yochai» False r ↔ r := by
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

end Talmud.IndependentReasoningReply
