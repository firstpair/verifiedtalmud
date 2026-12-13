import VerifiedTalmud.Catalog

namespace Talmud.HeirEnhancement
open Catalog
set_option autoImplicit false

def share (p : Person) (b g : Nat) := if p=«rabbi-yose-hagelili» then 2*(b+g) else 2*b

theorem added (b g : Nat) : share «rabbi-yose-hagelili» b g-2*b=2*g := by
  unfold share at *
  grind

theorem comparison (b g x y : Nat) (h : share «rabbi-yose-hagelili» b g=share «rabbi-yose-hagelili» x y) : (b<x ↔ y<g) ∧ (b=x ↔ g=y) := by
  unfold share at *
  grind

end Talmud.HeirEnhancement
