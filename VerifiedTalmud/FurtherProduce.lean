import VerifiedTalmud.Catalog

namespace Talmud.FurtherProduce
open Catalog
set_option autoImplicit false

def retained (p : Person) (n : Nat) (u : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (n≥2 ∧ ¬u)

theorem residual (n : Nat) (h : retained «rabbi-yehudah-b-ilai» n False) : retained «rabbi-yehudah-b-ilai» (n+1) False ∧ ¬retained «rabbi-yehudah-b-ilai» n True := by
  unfold retained at *
  grind

theorem boundary (n : Nat) : (¬retained «rabbi-yehudah-b-ilai» n False ∧ retained «rabbi-yehudah-b-ilai» (n+1) False) ↔ n=1 := by
  unfold retained at *
  grind

end Talmud.FurtherProduce
