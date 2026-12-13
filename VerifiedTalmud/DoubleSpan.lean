import VerifiedTalmud.Catalog

namespace Talmud.DoubleSpan
open Catalog
set_option autoImplicit false

def span (p : Person) (s d : Nat) := p=«rav-yosef-b-chiyya» ∧ d=s+s

theorem unique (s t d : Nat) (a : span «rav-yosef-b-chiyya» s d) (b : span «rav-yosef-b-chiyya» t d) : s=t ∧ d-s=t := by
  unfold span at *
  grind

theorem variation (s d k e : Nat) (a : span «rav-yosef-b-chiyya» s d) (b : span «rav-yosef-b-chiyya» (s+k) e) : e-d=k+k ∧ d≤e := by
  unfold span at *
  grind

end Talmud.DoubleSpan
