import VerifiedTalmud.Catalog

namespace Talmud.TemporaryDeparture
open Catalog
set_option autoImplicit false

def sign (p : Person) (i t x : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((i → ¬x) ∧ (¬i ∧ ¬t → x))

theorem question (i t : Prop) : (sign «rabbi-yochanan-b-napacha» i t True ∧ sign «rabbi-yochanan-b-napacha» i t False) ↔ ¬i ∧ t := by
  unfold sign at *
  grind

theorem settled (i t x : Prop) (h : sign «rabbi-yochanan-b-napacha» i t x) (y : ¬t) : (x ↔ ¬i) ∧ ¬sign «rabbi-yochanan-b-napacha» i t (¬x) := by
  unfold sign at *
  by_cases i <;> grind

end Talmud.TemporaryDeparture
