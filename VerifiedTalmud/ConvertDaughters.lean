import VerifiedTalmud.Catalog

namespace Talmud.ConvertDaughters
open Catalog
set_option autoImplicit false

def daughter (p : Person) (a e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ a ∧ e ∨ p=«rabbi-shimon-b-lakish» ∧ ¬a ∧ ¬e

theorem invariant (a e : Prop) (h : daughter «rabbi-yochanan-b-napacha» a e ∨ daughter «rabbi-shimon-b-lakish» a e) : (a ↔ e) ∧ (a ↔ daughter «rabbi-yochanan-b-napacha» a e) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold daughter at *
  grind

theorem neither (a e : Prop) : (¬daughter «rabbi-yochanan-b-napacha» a e ∧ ¬daughter «rabbi-shimon-b-lakish» a e) ↔ ¬(a ↔ e) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold daughter at *
  grind

end Talmud.ConvertDaughters
