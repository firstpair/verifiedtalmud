import VerifiedTalmud.Catalog

namespace Talmud.InwardPreference
open Catalog
set_option autoImplicit false

def argument (p : Person) (c r a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((c ∧ r → a))

theorem objection (c r : Prop) (x : argument «rabbi-yochanan-b-napacha» c r False) (h : c) : ¬r ∧ ¬argument «rabbi-yochanan-b-napacha» c True False := by
  unfold argument at *
  grind

theorem limit (c r : Prop) : (argument «rabbi-yochanan-b-napacha» c r True ∧ argument «rabbi-yochanan-b-napacha» c r False) ↔ ¬c ∨ ¬r := by
  unfold argument at *
  grind

end Talmud.InwardPreference
