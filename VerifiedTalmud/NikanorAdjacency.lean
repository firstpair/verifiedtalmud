import VerifiedTalmud.Catalog

namespace Talmud.NikanorAdjacency
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:12:3.
MODELING: Compare only two sources of protection for the twelfth, Tirion day itself and Meir’s day-before extension from the thirteenth. -/

def reached (p : Person) (day : Nat) (tirion : Prop) := p=«rabbi-meir» ∧ ((tirion ∧ day=12) ∨ day+1=13)

theorem cancellationEffect (day : Nat) (tirion : Prop) : reached «rabbi-meir» day tirion ↔ reached «rabbi-meir» day False := by
  unfold reached at *
  grind

theorem distinctContribution (day : Nat) (tirion : Prop) : reached «rabbi-meir» day tirion ∧ ¬(tirion ∧ day=12) ↔ day=12 ∧ ¬tirion := by
  unfold reached at *
  grind

end Talmud.NikanorAdjacency
