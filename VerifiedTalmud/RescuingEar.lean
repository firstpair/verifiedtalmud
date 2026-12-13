import VerifiedTalmud.Catalog

namespace Talmud.RescuingEar
open Catalog
set_option autoImplicit false

def rescue (p : Person) (i o l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i ∧ (o ∨ l))

theorem indirect (i o l : Prop) (x : rescue «rabbi-yochanan-b-napacha» i o l) (h : ¬o) : i ∧ l ∧ ¬rescue «rabbi-yochanan-b-napacha» i o False := by
  unfold rescue at *
  grind

theorem asymmetry (i o : Prop) : (rescue «rabbi-yochanan-b-napacha» i o True ∧ ¬rescue «rabbi-yochanan-b-napacha» o i True) ↔ i ∧ ¬o := by
  unfold rescue at *
  grind

end Talmud.RescuingEar
