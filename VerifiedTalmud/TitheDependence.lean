import VerifiedTalmud.Catalog

namespace Talmud.TitheDependence
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 3:7:8.
MODELING: Use Pinehas’s explanation of refusal. Assume tithe consumption here depends on receiving food from others. No claim about other recipients. -/

def reason (p : Person) (tithe : Prop) (receives : Prop) (knows : Prop) := p=«rabbi-pinehas-b-hama» ∧ (tithe → receives) ∧ (knows → ¬receives)

theorem incompatibility (tithe : Prop) (receives : Prop) (knows : Prop) : reason «rabbi-pinehas-b-hama» tithe receives knows → tithe → ¬knows := by
  unfold reason at *
  grind

theorem droppingDependence (tithe : Prop) (receives : Prop) (knows : Prop) : ¬tithe → knows → (reason «rabbi-pinehas-b-hama» tithe receives knows ↔ ¬receives) := by
  unfold reason at *
  grind

end Talmud.TitheDependence
