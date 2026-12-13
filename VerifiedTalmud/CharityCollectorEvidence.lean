import VerifiedTalmud.Catalog

namespace Talmud.CharityCollectorEvidence
open Catalog

/- SOURCE: Kiddushin 76b:9.
MODELING: Reconstruct the evidentiary argument as conditional on public disputes drawing out any defect. The publicity premise is local to this office. -/

def exposure (collector : Prop) (disputes : Prop) := collector → disputes

def notice (disputes : Prop) (defect : Prop) (rumor : Prop) := disputes ∧ defect → rumor

theorem inferenceFromSilence (collector : Prop) (disputes : Prop) (defect : Prop) (rumor : Prop) : exposure collector disputes → notice disputes defect rumor → collector → ¬rumor → ¬defect := by
  unfold exposure notice at *
  grind

theorem failureDiagnosis (collector : Prop) (disputes : Prop) (defect : Prop) (rumor : Prop) : defect → ¬rumor → (exposure collector disputes ∧ notice disputes defect rumor ↔ ¬collector ∧ ¬disputes) := by
  unfold exposure notice at *
  grind

end Talmud.CharityCollectorEvidence
