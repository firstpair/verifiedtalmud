import VerifiedTalmud.Catalog

namespace Talmud.DuskDrops
open Catalog
set_option autoImplicit false

def met (p : Person) (n : Nat) (d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (d ∨ 3≤n)

theorem shortfall (n : Nat) (d : Prop) (a : n<3) : (met «rabbi-yehudah-b-ilai» n d ↔ d) ∧ ¬met «rabbi-yehudah-b-ilai» n False := by
  unfold met at *
  grind

theorem remaining (n m : Nat) (h : n<3) : met «rabbi-yehudah-b-ilai» (n+m) False ↔ 3-n≤m := by
  unfold met at *
  grind

end Talmud.DuskDrops
