import VerifiedTalmud.Catalog

namespace Talmud.VesselDialect
open Catalog
set_option autoImplicit false

def mixed (p : Person) (x y : Nat) := p=«rav-pappa» ∧ 0<y ∧ y<x

theorem minimum (x y : Nat) (a : mixed «rav-pappa» x y) : 3≤x+y ∧ (x+y=3 ↔ x=2 ∧ y=1) := by
  unfold mixed at *
  grind

theorem switch (x y k : Nat) (a : mixed «rav-pappa» x y) (h : k≤x) : mixed «rav-pappa» (x-k) (y+k) ↔ 2*k<x-y := by
  unfold mixed at *
  grind

end Talmud.VesselDialect
