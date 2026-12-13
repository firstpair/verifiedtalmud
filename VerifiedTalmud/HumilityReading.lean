import VerifiedTalmud.Catalog

namespace Talmud.HumilityReading
open Catalog
set_option autoImplicit false

def humble (p : Person) (g h : Nat) := p=«rabbi-eliezer-b-r-yose-hagelili» ∧ (h<g)

theorem separate (g h : Nat) (x : humble «rabbi-eliezer-b-r-yose-hagelili» g h) : 0<g ∧ g-h>0 ∧ ¬humble «rabbi-eliezer-b-r-yose-hagelili» h g := by
  unfold humble at *
  grind

theorem growth (g h k : Nat) (x : humble «rabbi-eliezer-b-r-yose-hagelili» g h) : humble «rabbi-eliezer-b-r-yose-hagelili» (g+k) h ∧ (humble «rabbi-eliezer-b-r-yose-hagelili» g (h+k) ↔ k<g-h) := by
  unfold humble at *
  grind

end Talmud.HumilityReading
