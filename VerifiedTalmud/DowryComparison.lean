import VerifiedTalmud.Catalog

namespace Talmud.DowryComparison
open Catalog
set_option autoImplicit false

def balance (p : Person) (a f r : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (r=f-a)

theorem shortfall (a f r : Nat) (h : balance «rabbi-yehudah-b-ilai» a f r) : (r=0 ↔ f≤a) ∧ (a≤f → a+r=f) := by
  unfold balance at *
  grind

theorem contrast (a f e s r : Nat) (x : balance «rabbi-yehudah-b-ilai» a f r) (y : s=e-a) : r<s ↔ f<e ∧ a<e := by
  unfold balance at *
  grind

end Talmud.DowryComparison
