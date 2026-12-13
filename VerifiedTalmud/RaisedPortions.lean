import VerifiedTalmud.Catalog

namespace Talmud.RaisedPortions
open Catalog
set_option autoImplicit false

def portions (p : Person) (t b a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (t ∧ ¬b ∧ (a → t → b))

theorem objection (t b a : Prop) (x : portions «rabbi-yochanan-b-napacha» t b a) : ¬a ∧ ¬(t ↔ b) := by
  unfold portions at *
  grind

theorem change (t b : Prop) : (portions «rabbi-yochanan-b-napacha» t b False ∧ ¬portions «rabbi-yochanan-b-napacha» t b True) ↔ t ∧ ¬b := by
  unfold portions at *
  grind

end Talmud.RaisedPortions
