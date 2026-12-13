import VerifiedTalmud.Catalog

namespace Talmud.ConcealedGrave
open Catalog
set_option autoImplicit false

def exclusion (p : Person) (h a g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((h → ¬a) ∧ (h → ¬g))

theorem common (h a g : Prop) (x : exclusion «rabbi-yochanan-b-napacha» h a g) (y : a ∨ g) : ¬h ∧ ¬exclusion «rabbi-yochanan-b-napacha» True a g := by
  unfold exclusion at *
  grind

theorem asymmetry (h : Prop) : (exclusion «rabbi-yochanan-b-napacha» h True False ∧ exclusion «rabbi-yochanan-b-napacha» h False True) ↔ ¬h := by
  unfold exclusion at *
  grind

end Talmud.ConcealedGrave
