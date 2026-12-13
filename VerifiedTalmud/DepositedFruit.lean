import VerifiedTalmud.Catalog

namespace Talmud.DepositedFruit
open Catalog
set_option autoImplicit false

def sale (p : Person) (d s l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (d ∧ s ∧ ¬l)

theorem buy (d s : Prop) : ¬sale «rabbi-yochanan-b-napacha» d s True ∧ (sale «rabbi-yochanan-b-napacha» d s False ↔ d ∧ s) := by
  unfold sale at *
  grind

theorem oversight (d l : Prop) : (sale «rabbi-yochanan-b-napacha» d True l ∧ ¬sale «rabbi-yochanan-b-napacha» d False l) ↔ d ∧ ¬l := by
  unfold sale at *
  grind

end Talmud.DepositedFruit
