import VerifiedTalmud.Catalog

namespace Talmud.PiranObjection
open Catalog
set_option autoImplicit false

def reading (p : Person) (n t h s : Prop) := p=«rabbi-yohanan-b-nuri» ∧ ((n ∨ t ∨ h) ∧ (s → ¬n))

theorem remaining (n t h s : Prop) (x : reading «rabbi-yohanan-b-nuri» n t h s) (a : s) (b : ¬t) : h ∧ ¬n := by
  unfold reading at *
  grind

theorem insufficient : reading «rabbi-yohanan-b-nuri» False True False True ∧ reading «rabbi-yohanan-b-nuri» False False True True := by
  unfold reading at *
  grind

end Talmud.PiranObjection
