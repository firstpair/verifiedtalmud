import VerifiedTalmud.Catalog

namespace Talmud.SplitLapses
open Catalog
set_option autoImplicit false

def separate (p : Person) (a b : Nat) := p=«rav-zera» ∧ (a≥2 ∨ b≥2)

theorem gap (a b : Nat) (x : a+b≥2) (y : ¬separate «rav-zera» a b) : a=1 ∧ b=1 := by
  unfold separate at *
  grind

theorem change (a b k : Nat) (x : a+b=2) (y : ¬separate «rav-zera» a b) : (separate «rav-zera» (a+k) b ↔ 0<k) := by
  unfold separate at *
  grind

end Talmud.SplitLapses
