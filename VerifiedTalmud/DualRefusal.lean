import VerifiedTalmud.Catalog

namespace Talmud.DualRefusal
open Catalog
set_option autoImplicit false

def refusal (p : Person) (d f v : Prop) := p=«rav» ∧ ((v ↔ d ∨ f))

theorem daughter (d f v : Prop) (x : refusal «rav» d f v) : (v ∧ ¬f ↔ d ∧ ¬f) ∧ (f → v) := by
  unfold refusal at *
  grind

theorem independence (f v : Prop) : (refusal «rav» True f v ∧ refusal «rav» False f v) ↔ f ∧ v := by
  unfold refusal at *
  grind

end Talmud.DualRefusal
