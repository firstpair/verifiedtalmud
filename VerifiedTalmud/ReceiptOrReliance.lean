import VerifiedTalmud.Catalog

namespace Talmud.ReceiptOrReliance
open Catalog

/- SOURCE: Bava Metzia 49a:11–14.
MODELING: Test the rebuttal to the suggested receipt and redeposit. Actual receipt entails a property claim. The reported mere grievance excludes one. Treat reliance as a separate possible basis for the earlier permission. -/

def record (p : Person) (property : Prop) (grievanceOnly : Prop) := p=«rabbi-yochanan-b-napacha» ∧ grievanceOnly ∧ (grievanceOnly → ¬property)

def ledger (took : Prop) (property : Prop) := took → property

def permission (took : Prop) (relied : Prop) := took ∨ relied

theorem receiptEliminated (took : Prop) (property : Prop) (grievanceOnly : Prop) : record «rabbi-yochanan-b-napacha» property grievanceOnly → ledger took property → ¬took := by
  unfold record ledger at *
  grind

theorem positiveConclusionRequiresABridge (took : Prop) (property : Prop) (grievanceOnly : Prop) (relied : Prop) : record «rabbi-yochanan-b-napacha» property grievanceOnly → ledger took property → permission took relied → relied ∧ ¬property := by
  unfold record ledger permission at *
  grind

end Talmud.ReceiptOrReliance
