import VerifiedTalmud.Catalog

namespace Talmud.AnalogyConservation
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:1:3.
MODELING: Use the restrictions transmitted by Yose son of Abun for verbal analogy. Treat confirmation and non-abrogation as necessary conditions alongside a received basis. Contrast personal construction of a fortiori reasoning. -/

def allowed (p : Person) (received : Prop) (confirms : Prop) (overturns : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ received ∧ confirms ∧ ¬overturns

theorem conflictVeto (received : Prop) (confirms : Prop) (overturns : Prop) : received → confirms → (¬allowed «rebbi-yose-b-rebbu-abun» received confirms overturns ↔ overturns) := by
  unfold allowed at *
  grind

theorem recoveringTheMissingTest (received : Prop) (confirms : Prop) (overturns : Prop) : confirms → ¬overturns → (¬allowed «rebbi-yose-b-rebbu-abun» received confirms overturns ↔ ¬received) := by
  unfold allowed at *
  grind

end Talmud.AnalogyConservation
