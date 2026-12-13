import VerifiedTalmud.Catalog

namespace Talmud.VentureDivision
open Catalog
set_option autoImplicit false

def venture (p : Person) (g l a b : Nat) := p=«rava» ∧ (g≤l ∧ a=4*l-3*g ∧ b=4*(l-g))

theorem cost (g l a b : Nat) (x : venture «rava» g l a b) : a=b+g ∧ (a>b ↔ 0<g) := by
  unfold venture at *
  grind

theorem offset (g l a b k : Nat) (x : venture «rava» g l a b) : venture «rava» (g+k) (l+k) (a+k) b ∧ (a=b → g=0) := by
  unfold venture at *
  grind

end Talmud.VentureDivision
