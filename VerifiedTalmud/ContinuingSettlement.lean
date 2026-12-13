import VerifiedTalmud.Catalog

namespace Talmud.ContinuingSettlement
open Catalog
set_option autoImplicit false

def fulfillment (p : Person) (b s : Prop) := p=«rav-huna» ∧ b ∨ p=«rabbi-yochanan-b-napacha» ∧ s

theorem point (b s : Prop) (x : s → b) : ((fulfillment «rav-huna» b s ↔ fulfillment «rabbi-yochanan-b-napacha» b s) ↔ (b → s)) ∧ (fulfillment «rabbi-yochanan-b-napacha» b s → fulfillment «rav-huna» b s) := by
  have distinct : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold fulfillment at *
  grind

theorem loss (b : Prop) (x : b) : fulfillment «rav-huna» b False ∧ ¬ fulfillment «rabbi-yochanan-b-napacha» b False ∧ fulfillment «rabbi-yochanan-b-napacha» b True := by
  have distinct : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold fulfillment at *
  grind

end Talmud.ContinuingSettlement
