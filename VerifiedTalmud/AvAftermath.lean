import VerifiedTalmud.Catalog

namespace Talmud.AvAftermath
open Catalog
set_option autoImplicit false

def afterward (p : Person) (t d : Nat) (a : Prop) := t<d ∧ d<7 ∧ (p=«rabbi-shimon-b-lakish» ∧ a ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬a)

theorem window (t d : Nat) : (afterward «rabbi-shimon-b-lakish» t d True ∧ afterward «rabbi-yochanan-b-napacha» t d False) ↔ t<d ∧ d<7 := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold afterward at *
  grind

theorem sabbath (t d : Nat) (a : Prop) (h : afterward «rabbi-shimon-b-lakish» t d a ∨ afterward «rabbi-yochanan-b-napacha» t d a) : t<6 ∧ 0<d-t ∧ d-t≤6-t ∧ (t=5 → d=6) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold afterward at *
  grind

end Talmud.AvAftermath
