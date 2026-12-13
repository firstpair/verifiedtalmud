import VerifiedTalmud.Catalog

namespace Talmud.RobesInclusion
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:10:2.
MODELING: Compare the additional garb case in Meir’s rule with the rabbis’ two textual filters and their superior exclusion. Restrict the shared core to chief priests. -/

def expanded (p : Person) (priest : Prop) (anointed : Prop) (robes : Prop) (superior : Prop) := p=«rabbi-meir» ∧ priest ∧ ¬superior ∧ (anointed ∨ robes)

def narrow (priest : Prop) (anointed : Prop) (superior : Prop) := priest ∧ ¬superior ∧ anointed

theorem additionalReach (priest : Prop) (anointed : Prop) (robes : Prop) (superior : Prop) : expanded «rabbi-meir» priest anointed robes superior ∧ ¬narrow priest anointed superior ↔ priest ∧ ¬superior ∧ robes ∧ ¬anointed := by
  unfold expanded narrow at *
  grind

theorem garmentDependence (priest : Prop) (anointed : Prop) (superior : Prop) : priest → ¬superior → ((expanded «rabbi-meir» priest anointed True superior ↔ expanded «rabbi-meir» priest anointed False superior) ↔ anointed) := by
  unfold expanded at *
  grind

end Talmud.RobesInclusion
