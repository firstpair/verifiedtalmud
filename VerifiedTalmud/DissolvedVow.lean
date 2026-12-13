import VerifiedTalmud.Catalog

namespace Talmud.DissolvedVow
open Catalog
set_option autoImplicit false

def vows (p : Person) (m w d a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((m ∨ w ∨ d) ∧ ¬a)

theorem exception (m w d a : Prop) (h : vows «rabbi-yochanan-b-napacha» m w d a) : ¬a ∧ ¬vows «rabbi-yochanan-b-napacha» m w d True := by
  unfold vows at *
  grind

theorem broad (m w d : Prop) (c : Prop) : ((m ∨ w ∨ d ∨ c) ∧ ¬vows «rabbi-yochanan-b-napacha» m w d False) ↔ c ∧ ¬m ∧ ¬w ∧ ¬d := by
  unfold vows at *
  grind

end Talmud.DissolvedVow
