import VerifiedTalmud.Catalog

namespace Talmud.FoldedCloak
open Catalog
set_option autoImplicit false

def cloak (p : Person) (f l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (f → l)

theorem occupation (f a b : Prop) (h : cloak «rabbi-yochanan-b-napacha» f a) (k : cloak «rabbi-yochanan-b-napacha» f b) (x : f) : a ∧ b ∧ (a ↔ b) := by
  unfold cloak at *
  grind

theorem distinguish (f : Prop) : (cloak «rabbi-yochanan-b-napacha» f True ∧ cloak «rabbi-yochanan-b-napacha» f False) ↔ ¬f := by
  unfold cloak at *
  grind

end Talmud.FoldedCloak
