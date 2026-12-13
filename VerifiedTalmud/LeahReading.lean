import VerifiedTalmud.Catalog

namespace Talmud.LeahReading
open Catalog
set_option autoImplicit false

def reading (p : Person) (l h a : Prop) := p=«leah» ∧ ((l → a) ∧ ¬a ∧ (l ∨ h))

theorem alternative (l h a : Prop) (k : reading «leah» l h a) : h ∧ ¬l := by
  unfold reading at *
  grind

theorem sufficient (l h : Prop) : reading «leah» l h False ↔ h ∧ ¬l := by
  unfold reading at *
  grind

end Talmud.LeahReading
