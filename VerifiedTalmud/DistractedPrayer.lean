import VerifiedTalmud.Catalog

namespace Talmud.DistractedPrayer
open Catalog
set_option autoImplicit false

def distraction (p : Person) (k t : Prop) := p=«shmuel-(amora)» ∧ (k ∨ t)

theorem extension (k t : Prop) : (distraction «shmuel-(amora)» k t ∧ ¬k) ↔ t ∧ ¬k := by
  unfold distraction at *
  grind

theorem clear (k t : Prop) : ¬distraction «shmuel-(amora)» k t ↔ ¬k ∧ ¬t := by
  unfold distraction at *
  grind

end Talmud.DistractedPrayer
