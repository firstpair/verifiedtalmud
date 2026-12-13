import VerifiedTalmud.Catalog

namespace Talmud.JoinedDoughs
open Catalog
set_option autoImplicit false

def combine (p : Person) (m s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (m ∨ s)

theorem wheat (m s : Prop) : (combine «rabbi-yochanan-b-napacha» m s ∧ ¬s) ↔ m ∧ ¬s := by
  unfold combine at *
  grind

theorem contact (s : Prop) : (combine «rabbi-yochanan-b-napacha» False s ↔ combine «rabbi-yochanan-b-napacha» True s) ↔ s := by
  unfold combine at *
  grind

end Talmud.JoinedDoughs
