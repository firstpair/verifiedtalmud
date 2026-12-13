import VerifiedTalmud.Catalog

namespace Talmud.PriorAwareness
open Catalog
set_option autoImplicit false

def lapse (p : Person) (x y z : Nat) := p=«rabbi-akiva» ∧ (x<y ∧ y<z)

theorem interval (x y z : Nat) (h : lapse «rabbi-akiva» x y z) : x+2≤z ∧ lapse «rabbi-akiva» x (x+1) z := by
  unfold lapse at *
  grind

theorem single (x y z : Nat) (h : lapse «rabbi-akiva» x y z) : (∀ k, lapse «rabbi-akiva» x k z → k=y) ↔ z=x+2 := by
  unfold lapse at *
  constructor
  · intro f
    have a := f (x+1)
    have b := f (z-1)
    grind
  · grind

end Talmud.PriorAwareness
