import VerifiedTalmud.Catalog

namespace Talmud.BlastRange
open Catalog
set_option autoImplicit false

def water (p : Person) (g t : Nat) := p=«rav-zera» ∧ (t=21+9+6+9+3*g ∧ t≤48)

theorem single (g t : Nat) (h : water «rav-zera» g t) (a : 0<g) : g=1 ∧ t=48 := by
  unfold water at *
  grind

theorem grouped (g t : Nat) (h : water «rav-zera» g t) : t=3*(15+g) ∧ 15+g≤16 ∧ ¬water «rav-zera» (g+2) (t+6) := by
  unfold water at *
  grind

end Talmud.BlastRange
