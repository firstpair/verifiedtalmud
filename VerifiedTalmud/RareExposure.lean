import VerifiedTalmud.Catalog

namespace Talmud.RareExposure
open Catalog

/- SOURCE: Yoma 6b:4–5.
MODELING: Rava infers full communal permission from the omission of an extra separation. The competing answer leaves room for low frequency instead, without deciding between Ravinas. -/

def argument (p : Person) (omitted : Prop) (permitted : Prop) := p=rava ∧ (omitted → permitted)

def alternative (omitted : Prop) (permitted : Prop) (rare : Prop) := omitted → permitted ∨ rare

theorem counterreading (omitted : Prop) (permitted : Prop) (rare : Prop) : alternative omitted permitted rare ∧ ¬argument rava omitted permitted ↔ omitted ∧ rare ∧ ¬permitted := by
  unfold argument alternative at *
  grind

theorem extendingAgreement (omitted : Prop) (permitted : Prop) (rare : Prop) : ¬rare → (argument rava omitted permitted ↔ alternative omitted permitted rare) := by
  unfold argument alternative at *
  grind

end Talmud.RareExposure
