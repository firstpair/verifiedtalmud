import VerifiedTalmud.Catalog

namespace Talmud.WaterDrawerDistinctions
open Catalog
set_option autoImplicit false

def readings (p : Person) (d h a : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((a ↔ d ∧ h))

theorem human (d h a : Prop) (x : readings «rabbi-yose-b-chalafta» d h a) : (h → (a ↔ d)) ∧ (d → (a ↔ h)) := by
  unfold readings at *
  grind

theorem separation (d h : Prop) : (readings «rabbi-yose-b-chalafta» d h False ∧ (d ∨ h) ↔ d≠h) := by
  unfold readings at *
  grind

end Talmud.WaterDrawerDistinctions
