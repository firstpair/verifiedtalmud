import VerifiedTalmud.Catalog

namespace Talmud.MerchantRemedy
open Catalog
set_option autoImplicit false

def below (p : Person) (d t : Nat) := p=«rav-ashi» ∧ (0<d ∧ d<t)

theorem interval (d t : Nat) (h : below «rav-ashi» d t) : t≥2 ∧ d+1≤t := by
  unfold below at *
  grind

theorem edge (d t : Nat) (h : below «rav-ashi» d t) : ¬below «rav-ashi» (d+1) t ↔ d+1=t := by
  unfold below at *
  grind

end Talmud.MerchantRemedy
