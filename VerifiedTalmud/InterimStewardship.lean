import VerifiedTalmud.Catalog

namespace Talmud.InterimStewardship
open Catalog
set_option autoImplicit false

def interim (p : Person) (d b t : Nat) := p=«rav» ∧ d<t ∧ t<b

theorem window (d b : Nat) : interim «rav» d b (d+1) ↔ d+1<b := by
  unfold interim at *
  grind

theorem delay (d b t k : Nat) (h : interim «rav» d b t) : interim «rav» d b (t+k) ↔ k<b-t := by
  unfold interim at *
  grind

end Talmud.InterimStewardship
