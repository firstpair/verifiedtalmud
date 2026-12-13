import VerifiedTalmud.Catalog

namespace Talmud.FlightHierarchy
open Catalog

/- SOURCE: Berakhot 4b:26.
MODELING: Elijah’s four flights compared with the ordinary and plague counts in the teaching. No physical distance assumption. -/

def journey (p : Person) (flights : Nat) := p=«elijah» ∧ flights=4

def comparison (other : Nat) (plague : Prop) := (plague ∧ other=1) ∨ (¬plague ∧ other=8)

theorem rankReversal (flights : Nat) (other : Nat) (plague : Prop) : journey «elijah» flights → comparison other plague → (other<flights ↔ plague) := by
  unfold journey comparison at *
  grind

theorem ratioDifference (flights : Nat) (other : Nat) (plague : Prop) : journey «elijah» flights → comparison other plague → (other=2*flights ∨ 4*other=flights) := by
  unfold journey comparison at *
  grind

end Talmud.FlightHierarchy
