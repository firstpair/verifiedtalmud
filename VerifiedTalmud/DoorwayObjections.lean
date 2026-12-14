import VerifiedTalmud.Catalog

namespace Talmud.DoorwayObjections
open Catalog
set_option autoImplicit false

def answer (p : Person) (b d h : Prop) := p=«rava» ∧ (b ∧ (d → h))

theorem second (b d h : Prop) (a : b) (k : d) : answer «rava» b d h ↔ h := by
  unfold answer at *
  grind

theorem independent (b d h : Prop) (a : answer «rava» b d h) (k : ¬h) : b ∧ ¬d ∧ ¬answer «rava» False d h := by
  unfold answer at *
  grind

end Talmud.DoorwayObjections
