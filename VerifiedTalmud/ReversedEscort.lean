import VerifiedTalmud.Catalog

namespace Talmud.ReversedEscort
open Catalog

/- SOURCE: Sotah 40a:10.
MODELING: Use usual for the ordinary direction of escort and reversed for the return courtesy on the reported day. Test a proposed inference to reconciliation, not the motive of the participants. -/

def episode (p : Person) (reversed : Prop) (reconciled : Prop) := p=«rabbi-abahu» ∧ reversed ∧ ¬reconciled

def proposal (reversed : Prop) (reconciled : Prop) := reversed → reconciled

def qualified (usual : Prop) (reversed : Prop) (reconciled : Prop) := reversed ∧ ¬usual → reconciled

theorem counterexample (reversed : Prop) (reconciled : Prop) : episode «rabbi-abahu» reversed reconciled → ¬proposal reversed reconciled := by
  unfold episode proposal at *
  grind

theorem restrictionCannotHelp (usual : Prop) (reversed : Prop) (reconciled : Prop) : episode «rabbi-abahu» reversed reconciled → (qualified usual reversed reconciled ↔ usual) := by
  unfold episode qualified at *
  grind

end Talmud.ReversedEscort
