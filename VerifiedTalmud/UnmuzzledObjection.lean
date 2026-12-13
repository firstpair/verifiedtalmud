import VerifiedTalmud.Catalog

namespace Talmud.UnmuzzledObjection
open Catalog

/- SOURCE: Makkot 23a:3.
MODELING: Elazar ben Azarya’s protection against coercion in the specified case. Silence elsewhere gives no independent authorization. -/

def respected (p : Person) (afflicted : Prop) (objects : Prop) (compel : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (afflicted ∧ objects → ¬compel)

theorem evidenceFromViolation (afflicted : Prop) (objects : Prop) (compel : Prop) : ¬respected «rabbi-elazar-b-azaryah» afflicted objects compel ↔ afflicted ∧ objects ∧ compel := by
  unfold respected at *
  grind

theorem generalizationFails (afflicted : Prop) (objects : Prop) : ¬objects → respected «rabbi-elazar-b-azaryah» afflicted objects True ∧ respected «rabbi-elazar-b-azaryah» afflicted objects False := by
  unfold respected at *
  grind

end Talmud.UnmuzzledObjection
