import VerifiedTalmud.Catalog

namespace Talmud.SuspendedPriesthood
open Catalog

/- SOURCE: Horayot 12b:12.
MODELING: Compare the two possibilities in Rava’s unresolved question. Both exclude present service, but only temporary suspension retains the office and its widow restriction. -/

def possibilities (p : Person) (temporary : Prop) (service : Prop) (status : Prop) (widowBar : Prop) := p=rava ∧ ¬service ∧ (status ↔ temporary) ∧ (widowBar ↔ status)

theorem diagnosticRestriction (temporary : Prop) (service : Prop) (status : Prop) (widowBar : Prop) : possibilities rava temporary service status widowBar → (widowBar ↔ temporary) := by
  unfold possibilities at *
  grind

theorem uninformativeObservation (service : Prop) : ¬service → possibilities rava True service True True ∧ possibilities rava False service False False := by
  unfold possibilities at *
  grind

end Talmud.SuspendedPriesthood
