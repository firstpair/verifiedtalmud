import VerifiedTalmud.Catalog

namespace Talmud.AdjacentMeasureReadings
open Catalog
set_option autoImplicit false

def classification (p : Person) (c b g : Prop) := p=«rav» ∧ ((g ↔ ¬c ∧ b))

theorem common (c g : Prop) (h : classification «rav» c False g) : ¬g ∧ classification «rav» (¬c) False g := by
  unfold classification at *
  grind

theorem identify (c g : Prop) (h : classification «rav» c True g) : (g ↔ ¬c) ∧ ¬classification «rav» (¬c) True g := by
  unfold classification at *
  grind

end Talmud.AdjacentMeasureReadings
