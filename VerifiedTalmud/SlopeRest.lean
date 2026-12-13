import VerifiedTalmud.Catalog

namespace Talmud.SlopeRest
open Catalog
set_option autoImplicit false

def carved (p : Person) (w h : Nat) := p=«rabbi-meir» ∧ 0<w ∧ 0<h
def standard (w h : Nat) := 4≤w ∧ 4≤h

theorem exception (w h : Nat) (x : carved «rabbi-meir» w h) : ¬standard w h ↔ 1≤min w h ∧ min w h≤3 := by
  unfold carved at x
  unfold standard
  omega

theorem growth (w h d : Nat) (x : carved «rabbi-meir» w h) : (standard (w+d) (h+d) ∧ ¬standard w h) ↔ 0<4-min w h ∧ 4-min w h≤d ∧ min w h>0 := by
  unfold carved at x
  unfold standard
  omega

end Talmud.SlopeRest
