import VerifiedTalmud.Catalog

namespace Talmud.IntercessionEndpoint
open Catalog
set_option autoImplicit false

def untilPardon (p : Person) (a l f : Nat) := p=«moses» ∧ (a≤l ∧ f≤l)

theorem gap (a l f : Nat) (h : untilPardon «moses» a l f) : (a≤l ∧ f≤l) ∧ ¬(l<max a f) := by
  unfold untilPardon at *
  grind

theorem minimal (a l f : Nat) (x : untilPardon «moses» a l f) (y : ¬untilPardon «moses» a (l-1) f) : l=a ∨ l=f := by
  unfold untilPardon at *
  grind

end Talmud.IntercessionEndpoint
