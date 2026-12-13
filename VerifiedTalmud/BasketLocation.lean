import VerifiedTalmud.Catalog

namespace Talmud.BasketLocation
open Catalog
set_option autoImplicit false

def fit (p : Person) (m c : Prop) := p=«rav-zera» ∧ (¬m ∧ ¬c)

theorem unique (m c a : Prop) (x : m ∨ c ∨ a) (y : fit «rav-zera» m c) : a ∧ ¬(m ∨ c) := by
  unfold fit at *
  grind

theorem necessity (m c a : Prop) (z : a → ¬m ∧ ¬c) : (fit «rav-zera» m c ↔ a) ↔ m ∨ c ∨ a := by
  unfold fit at *
  grind

end Talmud.BasketLocation
