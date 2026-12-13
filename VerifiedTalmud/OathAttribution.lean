import VerifiedTalmud.Catalog

namespace Talmud.OathAttribution
open Catalog
set_option autoImplicit false

def attribution (p : Person) (y e l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((y ↔ ¬e) ∧ (l → ¬y))

theorem assignment (y e : Prop) (h : attribution «rabbi-yochanan-b-napacha» y e True) : e ∧ ¬y := by
  unfold attribution at *
  grind

theorem missing (l : Prop) : (attribution «rabbi-yochanan-b-napacha» True False l ∧ attribution «rabbi-yochanan-b-napacha» False True l) ↔ ¬l := by
  unfold attribution at *
  grind

end Talmud.OathAttribution
