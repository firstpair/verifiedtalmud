import VerifiedTalmud.Catalog

namespace Talmud.RepeatedLodgings
open Catalog

/- SOURCE: Arakhin 16b:17–18.
MODELING: Follow the explanation assigning the tent reading to established lodging and the journeys reading to temporary stops as well. Test a stop on a repeated itinerary. -/

def tent (p : Person) (permanent : Prop) (visited : Prop) (returned : Prop) := p=rav ∧ (visited ∧ permanent → returned)

def journey (p : Person) (visited : Prop) (returned : Prop) := p=«rabbi-yose-b-chanina» ∧ (visited → returned)

theorem disputedStop (permanent : Prop) (visited : Prop) (returned : Prop) : tent rav permanent visited returned ∧ ¬journey «rabbi-yose-b-chanina» visited returned ↔ visited ∧ ¬permanent ∧ ¬returned := by
  unfold tent journey at *
  grind

theorem unvisitedLocations (visited : Prop) : ¬visited → tent rav True visited False ∧ journey «rabbi-yose-b-chanina» visited False := by
  unfold tent journey at *
  grind

end Talmud.RepeatedLodgings
