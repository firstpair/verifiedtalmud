import VerifiedTalmud.Catalog

namespace Talmud.EvictedOccupant
open Catalog

/- SOURCE: Sukkah 31a:3–5.
MODELING: In Nahman’s reconstruction the occupancy test requires both treating the structure as borrowed and admitting another person’s sukkah. The separate wood case is excluded. -/

def evictedOccupant (p : Person) (landStolen : Prop) (borrowedAllowed : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬landStolen ∧ borrowedAllowed)

theorem criterion (borrowedAllowed : Prop) : (evictedOccupant «rav-nachman-b-yaakov» True borrowedAllowed ↔ evictedOccupant «rav-nachman-b-yaakov» False borrowedAllowed) ↔ ¬borrowedAllowed := by
  unfold evictedOccupant at *
  grind

theorem consequence (landStolen : Prop) : evictedOccupant «rav-nachman-b-yaakov» landStolen True ∧ ¬evictedOccupant «rav-nachman-b-yaakov» landStolen False ↔ ¬landStolen := by
  unfold evictedOccupant at *
  grind

end Talmud.EvictedOccupant
