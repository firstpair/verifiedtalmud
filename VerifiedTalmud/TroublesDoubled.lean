import VerifiedTalmud.Catalog

namespace Talmud.TroublesDoubled
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 9:16:2.
MODELING: For the consecutive increase and doubling reports read the latter relative to the increased level. This is a literal count model of rhetorical language. -/

def sequence (p : Person) (baseline : Nat) (increased : Nat) (later : Nat) := p=rabi ∧ baseline<increased ∧ later=2*increased

theorem compoundedIncrease (baseline : Nat) (increased : Nat) (later : Nat) : sequence rabi baseline increased later → 2*baseline+2≤later := by
  unfold sequence at *
  grind

theorem smallestIncrease (baseline : Nat) (increased : Nat) (later : Nat) : sequence rabi baseline increased later → (later=2*baseline+2 ↔ increased=baseline+1) := by
  unfold sequence at *
  grind

end Talmud.TroublesDoubled
