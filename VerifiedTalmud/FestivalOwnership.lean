import VerifiedTalmud.Catalog

namespace Talmud.FestivalOwnership
open Catalog
set_option autoImplicit false

def differences (p : Person) (r t d : Nat) := p=«rav-pinehas-b-rav-ami» ∧ (t+1=4 ∧ d=1 ∧ r+d=t)

theorem survive (r t d : Nat) (x : differences «rav-pinehas-b-rav-ami» r t d) : t=3 ∧ r=2 := by
  unfold differences at *
  grind

theorem ratio (r t d k : Nat) (x : differences «rav-pinehas-b-rav-ami» r t d) : r+k≥4 ↔ k≥2 := by
  unfold differences at *
  grind

end Talmud.FestivalOwnership
