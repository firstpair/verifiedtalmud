import VerifiedTalmud.Catalog

namespace Talmud.TwilightDomains
open Catalog
set_option autoImplicit false

def openAtDusk (p : Person) (c t : Nat) := p=«rav-chiya-b-ashi» ∧ t=0 ∧ 0<c

theorem join (c t a b : Nat) (h : openAtDusk «rav-chiya-b-ashi» c t) : openAtDusk «rav-chiya-b-ashi» (c+a) (t+b) ↔ b=0 := by
  unfold openAtDusk at *
  grind

theorem minimum (c t d : Nat) (h : 0<c) (k : d≤t) : openAtDusk «rav-chiya-b-ashi» c (t-d) ↔ d=t := by
  unfold openAtDusk at *
  grind

end Talmud.TwilightDomains
