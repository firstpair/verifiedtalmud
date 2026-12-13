import VerifiedTalmud.Catalog

namespace Talmud.MixedEnumeration
open Catalog
set_option autoImplicit false

def mixed (p : Person) (l e : Nat) := p=«rabbi-akiva» ∧ (l+e=4 ∧ 0<l ∧ 0<e)

theorem bounds (l e : Nat) (h : mixed «rabbi-akiva» l e) : l≤3 ∧ e≤3 := by
  unfold mixed at *
  grind

theorem balanced (l e : Nat) (h : mixed «rabbi-akiva» l e) : l=e ↔ l=2 ∧ e=2 := by
  unfold mixed at *
  grind

end Talmud.MixedEnumeration
