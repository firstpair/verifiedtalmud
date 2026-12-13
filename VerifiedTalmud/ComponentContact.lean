import VerifiedTalmud.Catalog

namespace Talmud.ComponentContact
open Catalog
set_option autoImplicit false

def torah (p : Person) (w i h : Prop) := p=«rava» ∧ (i ↔ w) ∧ (h ↔ w)

theorem split (w i h : Prop) (x : torah «rava» w i h) : ¬(i ∧ ¬h) ∧ (i ↔ h) := by
  unfold torah at *
  grind

theorem needed (w i h : Prop) (x : torah «rava» w i h) : (i ∧ ¬h ↔ False) ∧ ((¬i ∧ ¬h) ↔ ¬w) := by
  unfold torah at *
  grind

end Talmud.ComponentContact
