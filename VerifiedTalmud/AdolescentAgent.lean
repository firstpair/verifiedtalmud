import VerifiedTalmud.Catalog

namespace Talmud.AdolescentAgent
open Catalog
set_option autoImplicit false

def positions (p : Person) (s a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬s ∧ ¬a ∨ p=«rabbi-shimon-b-lakish» ∧ s ∧ a

theorem resolve (s a : Prop) (x : positions «rabbi-yochanan-b-napacha» s a ∨ positions «rabbi-shimon-b-lakish» s a) : (s ↔ a) ∧ (a ↔ positions «rabbi-shimon-b-lakish» s a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold positions at *
  grind

theorem exhaust (s a : Prop) : (¬positions «rabbi-yochanan-b-napacha» s a ∧ ¬positions «rabbi-shimon-b-lakish» s a) ↔ (s ↔ ¬a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold positions at *
  grind

end Talmud.AdolescentAgent
