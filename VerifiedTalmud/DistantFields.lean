import VerifiedTalmud.Catalog

namespace Talmud.DistantFields
open Catalog
set_option autoImplicit false

def lands (p : Person) (j g i u : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((j ∧ i ∨ g ∧ u))

theorem reverseDirection (j g i u : Prop) (h : lands «rabbi-yochanan-b-napacha» j g i u) : lands «rabbi-yochanan-b-napacha» g j u i := by
  unfold lands at *
  grind

theorem mismatch (i u : Prop) (h : lands «rabbi-yochanan-b-napacha» True False i u) (x : ¬lands «rabbi-yochanan-b-napacha» False True i u) : i ∧ ¬u := by
  unfold lands at *
  grind

end Talmud.DistantFields
