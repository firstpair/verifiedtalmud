import VerifiedTalmud.Catalog

namespace Talmud.LanguageProximity
open Catalog
set_option autoImplicit false

def dispersed (p : Person) (l t : Nat) := p=«rabbi-oshaya» ∧ (0<l ∧ l<t)

theorem outside (l t n : Nat) (x : dispersed «rabbi-oshaya» l t) (h : n≤l) : 0<t-l ∧ t-l≤t-n ∧ n≠t := by
  unfold dispersed at *
  grind

theorem twoRealms (l t : Nat) (x : dispersed «rabbi-oshaya» l t) : dispersed «rabbi-oshaya» (t-l) t ∧ t-(t-l)=l ∧ 2≤t := by
  unfold dispersed at *
  grind

end Talmud.LanguageProximity
