import VerifiedTalmud.Catalog

namespace Talmud.SinewSpan
open Catalog
set_option autoImplicit false

def span (p : Person) (s d : Nat) := p=«abaye» ∧ (s+4=d)

theorem overlap (s d t : Nat) (x : span «abaye» s d) (y : s≤t) : t<d ↔ t-s<4 := by
  unfold span at *
  grind

theorem touch (s d t : Nat) (x : span «abaye» s d) (y : span «abaye» d t) : t=s+8 ∧ ¬span «abaye» s t := by
  unfold span at *
  grind

end Talmud.SinewSpan
