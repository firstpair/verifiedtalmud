import VerifiedTalmud.Catalog

namespace Talmud.BuyerConcern
open Catalog
set_option autoImplicit false

def objection (p : Person) (v d e : Prop) := p=«rabbi-chiyya» ∧ (v ∧ (v → d) ∧ (e → d))

theorem defeats (v d e : Prop) (a : objection «rabbi-chiyya» v d e) : ¬(¬d ∧ ¬e) := by
  unfold objection at *
  grind

theorem revised : objection «rabbi-chiyya» True True False ∧ objection «rabbi-chiyya» True True True := by
  unfold objection at *
  grind

end Talmud.BuyerConcern
