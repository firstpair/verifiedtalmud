import VerifiedTalmud.Catalog

namespace Talmud.PilgrimLegs
open Catalog
set_option autoImplicit false

def texts (p : Person) (r k a : Prop) := p=«rabbi-tanchum» ∧ ((r ∨ k) ∧ ¬(r ∧ k) ∧ (k ∨ a))

theorem release (r k a : Prop) (x : texts «rabbi-tanchum» r k a) : (r → a) ∧ (¬a → k ∧ ¬r) := by
  unfold texts at *
  grind

theorem allocation (a : Prop) : (texts «rabbi-tanchum» True False a ↔ a) ∧ texts «rabbi-tanchum» False True a := by
  unfold texts at *
  grind

end Talmud.PilgrimLegs
