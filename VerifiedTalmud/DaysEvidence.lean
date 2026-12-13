import VerifiedTalmud.Catalog

namespace Talmud.DaysEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:7:5.
MODELING: Compare the reported thirty- and eight-day evidentiary markers in whole day counts only. Hold independent knowledge of full term aside. No biological inference. -/

def enough (p : Person) (human : Bool) (d : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (if human then 30 else 8)≤d

theorem window (d : Nat) : enough «rabban-shimon-b-gamliel-(ii)» false d ∧ ¬enough «rabban-shimon-b-gamliel-(ii)» true d ↔ 8≤d ∧ d≤29 := by
  simp [enough]; omega

theorem translate (d : Nat) : enough «rabban-shimon-b-gamliel-(ii)» false d ↔ enough «rabban-shimon-b-gamliel-(ii)» true (d+22) := by
  simp [enough]

end Talmud.DaysEvidence
