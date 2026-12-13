import VerifiedTalmud.Catalog

namespace Talmud.OralDivision
open Catalog
set_option autoImplicit false

def division (p : Person) (i m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i ∨ m) ∨ p=«rabbi-shimon-b-lakish» ∧ i

theorem gap (i m : Prop) : (division «rabbi-yochanan-b-napacha» i m ∧ ¬division «rabbi-shimon-b-lakish» i m) ↔ m ∧ ¬i := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold division at *
  grind

theorem outside (i m : Prop) (h : ¬division «rabbi-yochanan-b-napacha» i m) : ¬division «rabbi-shimon-b-lakish» i m ∧ ¬m ∧ ¬i := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold division at *
  grind

end Talmud.OralDivision
