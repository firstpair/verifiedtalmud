import VerifiedTalmud.Catalog

namespace Talmud.JourneyCounting
open Catalog

/- SOURCE: Sanhedrin 94b:18–19.
MODELING: Huna’s ten journeys meet the objection of excess names. Treat prophetic addresses as excluded candidates. No exhaustive identification of the list is assumed. -/

def reconciled (p : Person) (candidates : Nat) (addresses : Nat) := p=«rav-huna» ∧ candidates=10+addresses

theorem excessCriterion (candidates : Nat) (addresses : Nat) : reconciled «rav-huna» candidates addresses → (10<candidates ↔ addresses>0) := by
  unfold reconciled at *
  grind

theorem twoReinterpretations (candidates : Nat) (addresses : Nat) : reconciled «rav-huna» candidates addresses → (addresses=2 ↔ candidates=12) := by
  unfold reconciled at *
  grind

end Talmud.JourneyCounting
