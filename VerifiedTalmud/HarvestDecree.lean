import VerifiedTalmud.Catalog

namespace Talmud.HarvestDecree
open Catalog
set_option autoImplicit false

def institution (p : Person) (t d b : Prop) := p=«rabban-yochanan-b-zakkai» ∧ ((d → t) ∧ (t → b))

theorem agreement (t b : Prop) (x : institution «rabban-yochanan-b-zakkai» t True b) : b ∧ t ∧ ¬institution «rabban-yochanan-b-zakkai» False True b := by
  unfold institution at *
  grind

theorem ambiguity (d : Prop) : (institution «rabban-yochanan-b-zakkai» True d True ∧ institution «rabban-yochanan-b-zakkai» False d True) ↔ ¬d := by
  unfold institution at *
  grind

end Talmud.HarvestDecree
