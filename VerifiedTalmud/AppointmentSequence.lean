import VerifiedTalmud.Catalog

namespace Talmud.AppointmentSequence
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:1:4.
MODELING: Use the report's temporal sequence. Number events in strict order except that the appeal to the teachers can coincide with acceptance. No causal claim beyond the narrative. -/

def sequenceOf (a b : Person) (appeal accepted appointed rebuke lost : Nat) := a=«shemaya-the-teacher» ∧ b=«avtalyon» ∧ appeal≤accepted ∧ accepted<appointed ∧ appointed<rebuke ∧ rebuke<lost

theorem earliestEndpoint (appeal : Nat) (accepted : Nat) (appointed : Nat) (rebuke : Nat) (lost : Nat) : sequenceOf «shemaya-the-teacher» «avtalyon» appeal accepted appointed rebuke lost → appeal+3≤lost := by
  unfold sequenceOf at *
  grind

theorem tightReconstruction (appeal : Nat) (accepted : Nat) (appointed : Nat) (rebuke : Nat) (lost : Nat) : sequenceOf «shemaya-the-teacher» «avtalyon» appeal accepted appointed rebuke lost → appeal+3=lost → accepted=appeal ∧ appointed=appeal+1 ∧ rebuke=appeal+2 := by
  unfold sequenceOf at *
  grind

end Talmud.AppointmentSequence
