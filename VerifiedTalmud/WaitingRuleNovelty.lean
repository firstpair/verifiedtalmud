import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 34b:10. The Gemara rules out refusal by contradiction with Shmuel and divorce by redundancy with his prior waiting rule.
MODEL: Represent candidates as refusal, divorce or the residual case. Enforce both consistency and an explicit assumption that the statement contributes new information.
-/
namespace Talmud.WaitingRuleNovelty
open Catalog

def test (v : Person) (novel refusal divorce : Prop) := v=«shmuel-(amora)» ∧ ¬refusal ∧ (novel → ¬divorce)

theorem criterion (r d : Prop) :
    test «shmuel-(amora)» False r d ∧ ¬test «shmuel-(amora)» True r d ↔ d ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (r d : Prop) (h : r ∨ d) :
    ¬test «shmuel-(amora)» True r d ∧ (test «shmuel-(amora)» False r d ↔ ¬r) := by
  simp [test] at * <;> grind

end Talmud.WaitingRuleNovelty
