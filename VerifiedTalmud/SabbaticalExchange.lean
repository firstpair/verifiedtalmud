import VerifiedTalmud.Catalog

namespace Talmud.SabbaticalExchange
open Catalog
set_option autoImplicit false

def method (p : Person) (s r : Prop) := p=«rabbi-elazar-b-pedat» ∧ s ∨ p=«rabbi-yochanan-b-napacha» ∧ (s ∨ r)

theorem extra (s r : Prop) : method «rabbi-yochanan-b-napacha» s r ∧ ¬method «rabbi-elazar-b-pedat» s r ↔ ¬s ∧ r := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold method at *
  grind

theorem common (s r : Prop) : method «rabbi-yochanan-b-napacha» s r ∧ method «rabbi-elazar-b-pedat» s r ↔ s := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold method at *
  grind

end Talmud.SabbaticalExchange
