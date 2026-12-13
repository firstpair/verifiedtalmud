import VerifiedTalmud.Catalog

namespace Talmud.BuyerRecovery
open Catalog
set_option autoImplicit false

def claim (p : Person) (o t : Prop) := p=«rav» ∧ ¬o ∧ t ∨ p=«rabbi-yochanan-b-napacha» ∧ o

theorem route (o t : Prop) (x : claim «rav» o t ∨ claim «rabbi-yochanan-b-napacha» o t) (y : ¬t) : o ∧ claim «rabbi-yochanan-b-napacha» o t := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold claim at *
  grind

theorem failure (o t : Prop) : (¬claim «rav» o t ∧ ¬claim «rabbi-yochanan-b-napacha» o t) ↔ ¬o ∧ ¬t := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold claim at *
  grind

end Talmud.BuyerRecovery
