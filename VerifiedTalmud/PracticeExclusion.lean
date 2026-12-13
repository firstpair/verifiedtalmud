import VerifiedTalmud.Catalog

namespace Talmud.PracticeExclusion
open Catalog
set_option autoImplicit false

def excluded (p : Person) (h a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (h → ¬a)

theorem inverse (h a : Prop) (x : excluded «rabbi-yochanan-b-napacha» h a) (y : a) : ¬h ∧ ¬excluded «rabbi-yochanan-b-napacha» True a := by
  unfold excluded at *
  grind

theorem openCase (a : Prop) : (excluded «rabbi-yochanan-b-napacha» True a ∧ excluded «rabbi-yochanan-b-napacha» False a) ↔ ¬a := by
  unfold excluded at *
  grind

end Talmud.PracticeExclusion
