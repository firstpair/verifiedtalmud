import VerifiedTalmud.Catalog

namespace Talmud.RetractionAndConsensus
open Catalog

/- SOURCE: Chullin 55b:14.
MODELING: Read the reconciliation of Shimon ben Elazar's reports temporally. Test whether Meir dissented at each point. A withdrawal means dissent once present but no longer held. -/

def history (p : Person) (initially : Prop) (later : Prop) (withdrew : Prop) := p=«rabbi-meir» ∧ (withdrew ↔ initially ∧ ¬later)

theorem reconcilingTheReports (initially : Prop) (later : Prop) (withdrew : Prop) : history «rabbi-meir» initially later withdrew → initially → (¬later ↔ withdrew) := by
  unfold history at *
  grind

theorem consensusAlone  : history «rabbi-meir» False False False ∧ history «rabbi-meir» True False True := by
  unfold history at *
  grind

end Talmud.RetractionAndConsensus
