import VerifiedTalmud.Catalog

namespace Talmud.ThroatAndStomach
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (t s q : Nat) := p=«rabbi-yochanan-b-napacha» ∧ q≤t ∨ p=«rabbi-shimon-b-lakish» ∧ q≤s

theorem separation (t s q : Nat) : (sufficient «rabbi-yochanan-b-napacha» t s q ∧ ¬sufficient «rabbi-shimon-b-lakish» t s q) ↔ s<q ∧ q≤t := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold sufficient at *
  grind

theorem intact (t s q : Nat) (h : s≤t) : (sufficient «rabbi-shimon-b-lakish» t s q → sufficient «rabbi-yochanan-b-napacha» t s q) ∧ ((sufficient «rabbi-yochanan-b-napacha» t s q ↔ sufficient «rabbi-shimon-b-lakish» t s q) ↔ (q≤s ∨ t<q)) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold sufficient at *
  grind

end Talmud.ThroatAndStomach
