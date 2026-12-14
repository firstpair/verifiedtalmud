import VerifiedTalmud.Catalog

namespace Talmud.DisputeSequence
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:3:11.
MODELING: Elazar's reported rule refers to Rabbi's order of teaching. Hold subject matter fixed. No converse and no identification of which view Isaac held. -/

def directive (p : Person) (dispute : Nat) (plain : Nat) (follows : Prop) := p=rabi ∧ (dispute<plain → follows)

def contrary (follows : Prop) := ¬follows

theorem defeatingTheDirective (dispute : Nat) (plain : Nat) (follows : Prop) : contrary follows → (directive rabi dispute plain follows ↔ plain≤dispute) := by
  unfold directive contrary at *
  grind

theorem earlierDispute (dispute : Nat) (plain : Nat) (follows : Prop) : ∀ d : Nat, d≤dispute → directive rabi d plain follows → directive rabi dispute plain follows := by
  unfold directive at *
  grind

end Talmud.DisputeSequence
