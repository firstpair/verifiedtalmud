import VerifiedTalmud.Catalog

namespace Talmud.WickRepair
open Catalog
set_option autoImplicit false

def repair (p : Person) (n f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ n ∧ f

theorem contrast (n f : Prop) : repair «rabbi-yochanan-b-napacha» n f ∧ ¬repair «rabbi-yochanan-b-napacha» False f ↔ n ∧ f := by
  unfold repair at *
  grind

theorem distinguish (n f : Prop) (h : repair «rabbi-yochanan-b-napacha» n f) : n ∧ ¬repair «rabbi-yochanan-b-napacha» n False ∧ ¬repair «rabbi-yochanan-b-napacha» False f := by
  unfold repair at *
  grind

end Talmud.WickRepair
