import VerifiedTalmud.Catalog

namespace Talmud.StudyWarnings
open Catalog
set_option autoImplicit false

def warnings (p : Person) (a f r l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a → f) ∧ (r → l))

theorem contraposition (a f r l : Prop) (x : warnings «rabbi-yochanan-b-napacha» a f r l) (y : ¬f ∧ ¬l) : ¬a ∧ ¬r := by
  unfold warnings at *
  grind

theorem separation (f l : Prop) : (warnings «rabbi-yochanan-b-napacha» True f False l ∧ ¬warnings «rabbi-yochanan-b-napacha» False f True l) ↔ f ∧ ¬l := by
  unfold warnings at *
  grind

end Talmud.StudyWarnings
