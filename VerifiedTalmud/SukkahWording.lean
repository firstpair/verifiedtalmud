import VerifiedTalmud.Catalog

namespace Talmud.SukkahWording
open Catalog

/- SOURCE: Nedarim 16b:3–5.
MODELING: Use only Abaye's proposed distinction between the two quoted formulations. Test mutually opposed effects rather than settling later objections. -/

def rule (p : Person) (objectForm : Prop) (personal : Prop) (effective : Prop) := p=abaye ∧ (objectForm → effective) ∧ (personal → ¬effective)

theorem overlapImpossible (objectForm : Prop) (personal : Prop) (effective : Prop) : rule abaye objectForm personal effective → ¬(objectForm ∧ personal) := by
  unfold rule at *
  grind

theorem recoveringForm (objectForm : Prop) (personal : Prop) (effective : Prop) : rule abaye objectForm personal effective → objectForm ∨ personal → (effective ↔ objectForm) := by
  unfold rule at *
  grind

end Talmud.SukkahWording
