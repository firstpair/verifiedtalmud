import VerifiedTalmud.Catalog

namespace Talmud.CrossedBoundary
open Catalog
set_option autoImplicit false

def exempt (p : Person) (w b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (w ∨ b)

theorem gap (w b : Prop) : exempt «rabbi-yochanan-b-napacha» w b ∧ ¬b ↔ w ∧ ¬b := by
  unfold exempt at *
  grind

theorem agreement (w b : Prop) (x : w ∨ b) (a : ¬(w ∧ b)) : (exempt «rabbi-yochanan-b-napacha» w b ↔ b) ↔ ¬w := by
  unfold exempt at *
  grind

end Talmud.CrossedBoundary
