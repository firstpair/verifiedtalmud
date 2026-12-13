import VerifiedTalmud.Catalog

namespace Talmud.FestivalMeasures
open Catalog
set_option autoImplicit false

def delivery (p : Person) (f t d : Nat) := p=«abba-shaul-b-botnit» ∧ (f<t ∧ t≤d)

theorem delay (f t d : Nat) (h : delivery «abba-shaul-b-botnit» f t d) : f<d ∧ 0<d-f ∧ d-f=(t-f)+(d-t) := by
  unfold delivery at *
  grind

theorem margin (f t d k : Nat) (h : delivery «abba-shaul-b-botnit» f t d) : (delivery «abba-shaul-b-botnit» (f+k) t d ↔ k<t-f) ∧ ¬delivery «abba-shaul-b-botnit» d t d := by
  unfold delivery at *
  grind

end Talmud.FestivalMeasures
