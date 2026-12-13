import VerifiedTalmud.Catalog

namespace Talmud.FragileWitnesses
open Catalog
set_option autoImplicit false

def evidence (p : Person) (d l w : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d ∨ w) ∧ (l → ¬d))

theorem forget (d l w : Prop) (h : evidence «rabbi-yochanan-b-napacha» d l w) (a : l) : w ∧ ¬d := by
  unfold evidence at *
  grind

theorem alternative (d l w : Prop) (h : evidence «rabbi-yochanan-b-napacha» d l w) : (¬w → d ∧ ¬l) ∧ evidence «rabbi-yochanan-b-napacha» False l True := by
  unfold evidence at *
  grind

end Talmud.FragileWitnesses
