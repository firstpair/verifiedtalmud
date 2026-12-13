import VerifiedTalmud.Catalog

namespace Talmud.LunarLimit
open Catalog
set_option autoImplicit false

def interval (p : Person) (l s d : Nat) := p=«rav» ∧ (l≤d ∧ d≤s)

theorem remaining (l s d t : Nat) (x : interval «rav» l s d) (h : t<l) : 0<d-t ∧ l-t≤d-t ∧ d-t≤s-t := by
  unfold interval at *
  grind

theorem spread (l s d e : Nat) (x : interval «rav» l s d) (y : interval «rav» l s e) : e-d≤s-l ∧ (l=s → d=e) := by
  unfold interval at *
  grind

end Talmud.LunarLimit
