import VerifiedTalmud.Catalog

namespace Talmud.ParboiledDough
open Catalog
set_option autoImplicit false

def certain (p : Person) (h f : Prop) := p=«rav-zera» ∧ (h ∧ ¬f)

theorem future (h f : Prop) : (h ∧ ¬ certain «rav-zera» h f) ↔ h ∧ f := by
  unfold certain at *
  grind

theorem diagnosis (h f : Prop) (x : h) (y : ¬ certain «rav-zera» h f) : f ∧ certain «rav-zera» h (¬f) ∧ ¬ certain «rav-zera» False f := by
  unfold certain at *
  grind

end Talmud.ParboiledDough
