import VerifiedTalmud.Catalog

namespace Talmud.YavnehArc
open Catalog
set_option autoImplicit false

def arc (p : Person) (l e a b : Nat) := p=«rabban-gamliel» ∧ (l<e ∧ e<a ∧ e<b ∧ a≠b)

theorem minimum (l e a b : Nat) (h : arc «rabban-gamliel» l e a b) : l+3≤a ∨ l+3≤b := by
  unfold arc at *
  grind

theorem tight (l e a b : Nat) (h : arc «rabban-gamliel» l e a b) (x : a≤l+3) (y : b≤l+3) : e=l+1 ∧ a+b=2*l+5 := by
  unfold arc at *
  grind

end Talmud.YavnehArc
