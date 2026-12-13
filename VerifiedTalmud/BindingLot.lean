import VerifiedTalmud.Catalog

namespace Talmud.BindingLot
open Catalog
set_option autoImplicit false

def binding (p : Person) (n d k : Nat) := p=«rabbi-yose-b-chalafta» ∧ (d≤n ∧ 0<d ∧ k=n)

theorem undrawn (n d k : Nat) (h : binding «rabbi-yose-b-chalafta» n d k) (a : d<n) : 0<k-d ∧ k-d=n-d := by
  unfold binding at *
  grind

theorem early (n : Nat) (h : 2≤n) : binding «rabbi-yose-b-chalafta» n 1 n ∧ ¬ binding «rabbi-yose-b-chalafta» n 1 1 ∧ ¬ binding «rabbi-yose-b-chalafta» n 0 n := by
  unfold binding at *
  grind

end Talmud.BindingLot
