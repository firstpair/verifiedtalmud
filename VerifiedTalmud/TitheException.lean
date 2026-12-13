import VerifiedTalmud.Catalog

namespace Talmud.TitheException
open Catalog
set_option autoImplicit false

def testing (p : Person) (t a : Prop) := p=«rabbi-oshaya» ∧ ((¬t → ¬a) ∧ (t → a))

theorem scopeTest (t a : Prop) (h : testing «rabbi-oshaya» t a) : (a → t) ∧ (¬a → ¬t) := by
  unfold testing at *
  grind

theorem blanket : ¬∃ a : Prop, testing «rabbi-oshaya» True a ∧ testing «rabbi-oshaya» False a := by
  unfold testing at *
  grind

end Talmud.TitheException
