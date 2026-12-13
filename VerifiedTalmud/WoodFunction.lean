import VerifiedTalmud.Catalog

namespace Talmud.WoodFunction
open Catalog

/- SOURCE: Chullin 129a:10.
MODELING: Abaye’s objection requires the vessel attachment to retain its identity as food. The response treats it functionally as wood. -/

def woodFunction (p : Person) (food : Prop) (severe : Prop) (torah : Prop) := p=abaye ∧ (¬(food ∧ severe ∧ torah))

theorem criterion (food : Prop) (severe : Prop) (torah : Prop) (h : woodFunction abaye food severe torah) (f : food) (s : severe) : ¬torah := by
  unfold woodFunction at *
  grind

theorem consequence (food : Prop) : woodFunction abaye food True True ↔ ¬food := by
  unfold woodFunction at *
  grind

end Talmud.WoodFunction
