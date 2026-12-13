import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 137a:1-5. The two baraitot on successive gifts distinguish principal from produce for Rabbi and completed sale from initial permission for Rabban Shimon ben Gamliel.
MODEL: Test whether a transfer may stand in the relevant posture, with p marking produce and c a completed transaction. Distinguish retrospective effectiveness from prospective advice.
-/
namespace Talmud.SuccessiveGiftSaleRecovery
open Catalog

def test (v : Person) (p c : Prop) := p ∨ (v=«rabban-shimon-b-gamliel-(ii)» ∧ c)

theorem criterion (p c : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» p c ∧ ¬test «rabi» p c ↔ c ∧ ¬p := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (p c : Prop) :
    (test «rabi» p c ↔ test «rabi» p (¬c)) ∧ ((test «rabban-shimon-b-gamliel-(ii)» p c ↔ test «rabban-shimon-b-gamliel-(ii)» p (¬c)) ↔ p) := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.SuccessiveGiftSaleRecovery
