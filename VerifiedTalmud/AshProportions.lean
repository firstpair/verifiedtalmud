import VerifiedTalmud.Catalog

namespace Talmud.AshProportions
open Catalog
set_option autoImplicit false

def measure (p : Person) (h t : Nat) := p=«rabbi-chiyya» ∧ (0<h ∧ (t=100*h ∨ t=500*h))

theorem incompatible (h t : Nat) (x : measure «rabbi-chiyya» h t) : (t=100*h ↔ t≠500*h) := by
  unfold measure at *
  grind

theorem growth (h t t' : Nat) (x : measure «rabbi-chiyya» h t) (y : measure «rabbi-chiyya» h t') (z : t<t') : t'=5*t := by
  unfold measure at *
  grind

end Talmud.AshProportions
