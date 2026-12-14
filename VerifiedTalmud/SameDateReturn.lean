import VerifiedTalmud.Catalog

namespace Talmud.SameDateReturn
open Catalog
set_option autoImplicit false

def reading (p : Person) (d c r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → r) ∧ (c → ¬r))

theorem reconcile (d c r : Prop) (h : reading «rabbi-yochanan-b-napacha» d c r) : (d → ¬c) ∧ (c → ¬d) := by
  unfold reading at *
  grind

theorem openCase (d c : Prop) : (reading «rabbi-yochanan-b-napacha» d c True ∧ reading «rabbi-yochanan-b-napacha» d c False ↔ ¬d ∧ ¬c) := by
  unfold reading at *
  grind

end Talmud.SameDateReturn
