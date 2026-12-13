import VerifiedTalmud.Catalog

namespace Talmud.ValuationReductio
open Catalog

/- SOURCE: Arakhin 4a:14.
MODELING: Rava challenges applying a proposed restriction from valuation status to the guilt offering. Transfer marks acceptance of the proposed general rule. -/

def objection (p : Person) (valued : Prop) (eligible : Prop) (transfer : Prop) := p=rava ∧ (transfer → eligible → valued)

theorem excludedValuation (valued : Prop) (eligible : Prop) (transfer : Prop) : objection rava valued eligible transfer → ¬valued → eligible → ¬transfer := by
  unfold objection at *
  grind

theorem exactFailure (valued : Prop) (eligible : Prop) (transfer : Prop) : ¬objection rava valued eligible transfer ↔ transfer ∧ eligible ∧ ¬valued := by
  unfold objection at *
  grind

end Talmud.ValuationReductio
