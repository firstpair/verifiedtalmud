import VerifiedTalmud.Catalog

namespace Talmud.CountedGoods
open Catalog
set_option autoImplicit false

def counting (p : Person) (a c v : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (v ↔ a) ∨ p=«rabbi-shimon-b-lakish» ∧ (v ↔ c)

theorem occasionally (a c : Prop) : (¬counting «rabbi-yochanan-b-napacha» a c True ∧ counting «rabbi-shimon-b-lakish» a c True) ↔ c ∧ ¬a := by
  have neq : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold counting at *
  grind

theorem order (a c v : Prop) (x : a → c) (y : counting «rabbi-yochanan-b-napacha» a c v) (h : v) : counting «rabbi-shimon-b-lakish» a c v ∧ c := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold counting at *
  grind

end Talmud.CountedGoods
