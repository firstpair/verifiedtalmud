import VerifiedTalmud.Catalog

namespace Talmud.WageDenial
open Catalog
set_option autoImplicit false

def plea (p : Person) (w d m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((w → ¬d) ∧ (m → d))

theorem blocked (w d m : Prop) (x : plea «rabbi-yochanan-b-napacha» w d m) (h : w) : ¬m ∧ ¬d := by
  unfold plea at *
  grind

theorem eliminate (w m : Prop) : (plea «rabbi-yochanan-b-napacha» w True m ∨ plea «rabbi-yochanan-b-napacha» w False m) ↔ ¬(w ∧ m) := by
  unfold plea at *
  grind

end Talmud.WageDenial
