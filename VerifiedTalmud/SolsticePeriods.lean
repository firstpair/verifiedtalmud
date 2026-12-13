import VerifiedTalmud.Catalog

namespace Talmud.SolsticePeriods
open Catalog
set_option autoImplicit false

def prayer (p : Person) (g t f : Prop) := p=«rav» ∧ (g ∨ t ∧ f)

theorem additional (g t f : Prop) : (prayer «rav» g t f ∧ ¬g) ↔ ¬g ∧ t ∧ f := by
  unfold prayer at *
  grind

theorem sensitivity (g t : Prop) : (prayer «rav» g t True ∧ ¬prayer «rav» g t False) ↔ ¬g ∧ t := by
  unfold prayer at *
  grind

end Talmud.SolsticePeriods
