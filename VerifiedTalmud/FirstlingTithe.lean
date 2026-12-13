import VerifiedTalmud.Catalog

namespace Talmud.FirstlingTithe
open Catalog
set_option autoImplicit false

def firstling (p : Person) (j f o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((f ↔ j) ∧ (o → f))

theorem contrast (j f o : Prop) (x : firstling «rabbi-yochanan-b-napacha» j f o) : (o → j) ∧ (¬j → ¬o ∧ ¬f) := by
  unfold firstling at *
  grind

theorem openQuestion (j f : Prop) : (firstling «rabbi-yochanan-b-napacha» j f False ∧ firstling «rabbi-yochanan-b-napacha» j f True) ↔ j ∧ f := by
  unfold firstling at *
  grind

end Talmud.FirstlingTithe
