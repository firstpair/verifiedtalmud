import VerifiedTalmud.Catalog

namespace Talmud.StrandCount
open Catalog
set_option autoImplicit false

def strands (p : Person) (g h t : Nat) := p=«mar-b-rav-ashi» ∧ (0<g ∧ 0<h ∧ t=g-1+h)

theorem restore (g h t : Nat) (x : strands «mar-b-rav-ashi» g h t) (y : g=15) : t=16 ↔ h=2 := by
  unfold strands at *
  grind

theorem shortfall (g h t : Nat) (x : strands «mar-b-rav-ashi» g h t) (y : t=16) : 16-g=h-1 ∧ g≤16 := by
  unfold strands at *
  grind

end Talmud.StrandCount
