import VerifiedTalmud.Catalog

namespace Talmud.PurityReversal
open Catalog
set_option autoImplicit false

def reversal (p : Person) (t i a q : Nat) := p=«rav-ashi» ∧ (t<i ∧ t+a>i+q)

theorem surplus (t i a q : Nat) (x : reversal «rav-ashi» t i a q) : a>q ∧ a-q>i-t := by
  unfold reversal at *
  grind

theorem knifeEdge (t i a q : Nat) (h : t<i) (e : a=q+(i-t)) : ¬reversal «rav-ashi» t i a q ∧ reversal «rav-ashi» t i (a+1) q := by
  unfold reversal at *
  grind

end Talmud.PurityReversal
