import VerifiedTalmud.Catalog

namespace Talmud.VesselSideCase
open Catalog

/- SOURCE: Bava Kamma 16a:15–17.
MODELING: Use Elazar's proposal that ordinary classification in the baraita concerns side contact. Keep both sizes in view. -/

def answer (p : Person) (side : Prop) (usual : Prop) := p=«rabbi-elazar-b-pedat» ∧ (usual → side)

def sizeRule (small : Prop) (usual : Prop) := small → usual

theorem distinguishingInstances (small : Prop) (side : Prop) (usual : Prop) : answer «rabbi-elazar-b-pedat» side usual → small → ¬side → ¬sizeRule small usual := by
  unfold answer sizeRule at *
  grind

theorem sizeIsIrrelevantToThisAnswer (side : Prop) (usual : Prop) : answer «rabbi-elazar-b-pedat» side usual → usual → ¬answer «rabbi-elazar-b-pedat» (¬side) usual := by
  unfold answer at *
  grind

end Talmud.VesselSideCase
