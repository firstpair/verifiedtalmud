import VerifiedTalmud.Catalog

namespace Talmud.PriorDesignation
open Catalog
set_option autoImplicit false

def counts (p : Person) (n x : Nat) (d : Prop) := p=«ravin» ∧ 0<n ∧ (d → x=n) ∧ (¬d → x=1)

theorem agreement (n x : Nat) : counts «ravin» n x True ∧ counts «ravin» n x False ↔ n=1 ∧ x=1 := by
  unfold counts at *
  grind

theorem difference (n x y : Nat) (h : counts «ravin» n x True) (k : counts «ravin» n y False) : x-y=n-1 ∧ (x=y ↔ n=1) := by
  unfold counts at *
  grind

end Talmud.PriorDesignation
