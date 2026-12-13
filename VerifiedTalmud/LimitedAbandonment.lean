import VerifiedTalmud.Catalog

namespace Talmud.LimitedAbandonment
open Catalog
set_option autoImplicit false

def abandon (p : Person) (t v : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ (v ↔ t)) ∨ (p=«rabbi-shimon-b-lakish» ∧ ¬v)

theorem valid (t v : Prop) (x : abandon «rabbi-yochanan-b-napacha» t v ∨ abandon «rabbi-shimon-b-lakish» t v) (h : v) : t ∧ ¬abandon «rabbi-shimon-b-lakish» t v := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold abandon at *
  grind

theorem common (t v : Prop) : (abandon «rabbi-yochanan-b-napacha» t v ∧ abandon «rabbi-shimon-b-lakish» t v) ↔ ¬t ∧ ¬v := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold abandon at *
  grind

end Talmud.LimitedAbandonment
