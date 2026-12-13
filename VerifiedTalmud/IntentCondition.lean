import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 26b:4-6. Rabban Shimon ben Gamliel distinguishes intention to harm from intended treatment in the emancipation discussion.
MODEL: Compare the intention requirement with an outcome test restricted to the qualifying injuries under discussion.
-/
namespace Talmud.IntentCondition
open Catalog

def test (v : Person) (injury intent : Prop) := injury ∧ (v=«rabban-shimon-b-gamliel-(ii)» → intent)

theorem dispute (i j : Prop) :
    (i ∧ ¬test «rabban-shimon-b-gamliel-(ii)» i j) ↔ i ∧ ¬j := by
  simp [test] at * <;> grind

theorem persistence (i j : Prop) (h : ¬j) :
    ¬test «rabban-shimon-b-gamliel-(ii)» i j ∧ (test «rabban-shimon-b-gamliel-(ii)» i True ↔ i) := by
  simp [test] at * <;> grind

end Talmud.IntentCondition
