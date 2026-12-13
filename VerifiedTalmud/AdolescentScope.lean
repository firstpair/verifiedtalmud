import VerifiedTalmud.Catalog

namespace Talmud.AdolescentScope
open Catalog
set_option autoImplicit false

def counts (p : Person) (u a m r : Nat) := p=«rabbi-meir» ∧ (m=a ∧ r=a+u)

theorem scope (u a m r : Nat) (x : counts «rabbi-meir» u a m r) : m≤r ∧ r-m=u ∧ (r=m ↔ u=0) := by
  unfold counts at *
  grind

theorem mix (u a m r v b : Nat) (x : counts «rabbi-meir» u a m r) (y : counts «rabbi-meir» v b m r) : u=v ∧ a=b := by
  unfold counts at *
  grind

end Talmud.AdolescentScope
