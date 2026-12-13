import VerifiedTalmud.Catalog

namespace Talmud.HouseBudget
open Catalog
set_option autoImplicit false

def budget (p : Person) (f h x y : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (x<f ∧ h<y ∧ x+y=f+h)

theorem transfer (f h x y : Nat) (u : budget «rabbi-yehudah-b-ilai» f h x y) : f-x=y-h ∧ 0<y-h := by
  unfold budget at *
  grind

theorem priority (f h x y : Nat) (u : budget «rabbi-yehudah-b-ilai» f h x y) : x<y ↔ f<h+(f-x)+(f-x) := by
  unfold budget at *
  grind

end Talmud.HouseBudget
