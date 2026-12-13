import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 33b:6. Rabbi permits separate cancellation and Rabban Shimon ben Gamliel requires both agents present.
MODEL: Test an attempted cancellation before the first agent, keeping authority and content fixed.
-/
namespace Talmud.TwoAgentPresence
open Catalog

def test (v : Person) (first second : Prop) := first ∧ (v=«rabi» ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ second)

theorem criterion (a b : Prop) :
    test «rabi» a b ∧ ¬test «rabban-shimon-b-gamliel-(ii)» a b ↔ a ∧ ¬b := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» a b ↔ test «rabi» a b ∧ test «rabi» b a := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.TwoAgentPresence
