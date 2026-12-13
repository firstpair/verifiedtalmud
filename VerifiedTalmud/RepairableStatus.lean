import VerifiedTalmud.Catalog

namespace Talmud.RepairableStatus
open Catalog

/- SOURCE: Pesachim 69b:7–8.
MODELING: Rava distinguishes someone still requiring preparation from one fundamentally unable to participate. Test the explanatory distinction only, without adopting a final ruling. -/

def potential (p : Person) (ready : Prop) (remediable : Prop) := p=rava ∧ (ready ∨ remediable)

theorem criterion (ready : Prop) (remediable : Prop) : potential rava ready remediable ∧ ¬ready ↔ remediable ∧ ¬ready := by
  unfold potential at *
  grind

theorem consequence (ready : Prop) (remediable : Prop) : ¬potential rava ready remediable ↔ ¬ready ∧ ¬remediable := by
  unfold potential at *
  grind

end Talmud.RepairableStatus
