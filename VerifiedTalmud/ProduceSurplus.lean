import VerifiedTalmud.Catalog

namespace Talmud.ProduceSurplus
open Catalog
set_option autoImplicit false

def residual (p : Person) (v d h : Nat) := p=«rabbi-akiva» ∧ (h=v-d)

theorem partition (v d h : Nat) (x : residual «rabbi-akiva» v d h) : min v d + h=v ∧ (0<h ↔ d<v) := by
  unfold residual at *
  grind

theorem increase (v d h k : Nat) (x : residual «rabbi-akiva» v d h) : residual «rabbi-akiva» (v+k) d (h+k) ↔ d≤v ∨ k=0 := by
  unfold residual at *
  grind

end Talmud.ProduceSurplus
