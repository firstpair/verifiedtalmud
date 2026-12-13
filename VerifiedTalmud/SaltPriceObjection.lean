import VerifiedTalmud.Catalog

namespace Talmud.SaltPriceObjection
open Catalog
set_option autoImplicit false

def story (p : Person) (k c a : Prop) := p=«rava» ∧ ((¬c → ¬k) ∧ (c → a))

theorem counter (k a : Prop) : (¬story «rava» k True a ∧ ¬ story «rava» k False a) ↔ k ∧ ¬a := by
  unfold story at *
  grind

theorem evidence (k c a : Prop) (x : story «rava» k c a) (y : k) : c ∧ a := by
  unfold story at *
  grind

end Talmud.SaltPriceObjection
