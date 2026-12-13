import VerifiedTalmud.Catalog

namespace Talmud.ExceptionsDirective
open Catalog
set_option autoImplicit false

def compel (p : Person) (m c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (c ↔ m) ∨ p=«rav-nachman-b-yaakov» ∧ ¬c

theorem point (m a b : Prop) (x : compel «rabbi-yochanan-b-napacha» m a) (y : compel «rav-nachman-b-yaakov» m b) : (¬(a ↔ b) ↔ m) ∧ (b → a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-nachman-b-yaakov» := by decide
  unfold compel at *
  grind

theorem acquiescence (m c : Prop) (x : compel «rabbi-yochanan-b-napacha» m c) (y : compel «rav-nachman-b-yaakov» m c) : ¬m ∧ ¬c ∧ ¬ compel «rabbi-yochanan-b-napacha» True c := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-nachman-b-yaakov» := by decide
  unfold compel at *
  grind

end Talmud.ExceptionsDirective
