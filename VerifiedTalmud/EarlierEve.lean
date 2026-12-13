import VerifiedTalmud.Catalog

namespace Talmud.EarlierEve
open Catalog
set_option autoImplicit false

def bar (n m t : Nat) (e : Prop) := ((e ∧ n≤t) ∨ m≤t)

theorem gap (n m t : Nat) : (bar n m t True ∧ ¬ bar n m t False) ↔ n≤t ∧ t<m := by
  unfold bar at *
  grind

theorem size (n m t : Nat) (h : n≤m) (k : n≤t) : (bar n m t True ∧ ¬ bar n m t False) ↔ t-n<m-n := by
  unfold bar at *
  grind

end Talmud.EarlierEve
