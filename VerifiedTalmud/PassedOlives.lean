import VerifiedTalmud.Catalog

namespace Talmud.PassedOlives
open Catalog
set_option autoImplicit false

def ordinary (p : Person) (f t r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (f ∧ ¬t ∧ ¬r)

theorem trellis (f r : Prop) : (ordinary «rabbi-yochanan-b-napacha» f False r ∧ ¬ordinary «rabbi-yochanan-b-napacha» f True r) ↔ f ∧ ¬r := by
  unfold ordinary at *
  grind

theorem reach (f t : Prop) : (ordinary «rabbi-yochanan-b-napacha» f t False ∧ ¬ ordinary «rabbi-yochanan-b-napacha» f t True) ↔ f ∧ ¬t := by
  unfold ordinary at *
  grind

end Talmud.PassedOlives
