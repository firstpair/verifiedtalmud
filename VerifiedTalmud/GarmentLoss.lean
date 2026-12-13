import VerifiedTalmud.Catalog

namespace Talmud.GarmentLoss
open Catalog
set_option autoImplicit false

def separate (p : Person) (n t : Nat) := p=«yehudah-b-tema» ∧ (0<n ∧ t=n)

theorem joint (n t : Nat) (h : separate «yehudah-b-tema» n t) : (t=1 ↔ n=1) ∧ t-1=n-1 := by
  unfold separate at *
  grind

theorem divide (a b t u : Nat) (h : separate «yehudah-b-tema» a t) (x : separate «yehudah-b-tema» b u) : separate «yehudah-b-tema» (a+b) (t+u) ∧ 2≤t+u := by
  unfold separate at *
  grind

end Talmud.GarmentLoss
