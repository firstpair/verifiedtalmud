import VerifiedTalmud.Catalog

namespace Talmud.ScholarsGift
open Catalog

/- SOURCE: Chullin 133a:9.
MODELING: Rav Yosef's gift to the needy neighboring scholar. Compare the reported regular arrangement with a physical receipt prerequisite within this route. -/

def usual (neighbor : Prop) (need : Prop) (received : Prop) := neighbor ∧ need ∧ received

def expanded (p : Person) (neighbor : Prop) (need : Prop) (received : Prop) (regular : Prop) := p=«rav-yosef-b-chiyya» ∧ neighbor ∧ need ∧ (received ∨ regular)

theorem beforeReceipt (neighbor : Prop) (need : Prop) (received : Prop) (regular : Prop) : expanded «rav-yosef-b-chiyya» neighbor need received regular ∧ ¬usual neighbor need received ↔ regular ∧ neighbor ∧ need ∧ ¬received := by
  unfold usual expanded at *
  grind

theorem unchangedCases (neighbor : Prop) (need : Prop) (received : Prop) (regular : Prop) : ¬regular ∨ received → (usual neighbor need received ↔ expanded «rav-yosef-b-chiyya» neighbor need received regular) := by
  unfold usual expanded at *
  grind

end Talmud.ScholarsGift
