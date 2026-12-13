import VerifiedTalmud.Catalog

namespace Talmud.ExchangedCoin
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:8:7.
MODELING: Distinguish Rabban Simeon's tithe requirement from Yose's proposed inference to financial responsibility for lost exchange money. Do not treat the latter as a formal consequence without a bridge. -/

def report (p : Person) (exchanged : Prop) (tithe : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (exchanged → tithe)

def inference (loss : Prop) (responsible : Prop) := loss → responsible

theorem independentQuestion (exchanged : Prop) (tithe : Prop) (loss : Prop) : report «rabban-shimon-b-gamliel-(ii)» exchanged tithe → exchanged → loss → tithe ∧ inference loss True ∧ ¬inference loss False := by
  unfold report inference at *
  grind

theorem requiredBridge (exchanged : Prop) (tithe : Prop) (loss : Prop) (responsible : Prop) : report «rabban-shimon-b-gamliel-(ii)» exchanged tithe → exchanged → (tithe ∧ loss → responsible) → inference loss responsible := by
  unfold report inference at *
  grind

end Talmud.ExchangedCoin
