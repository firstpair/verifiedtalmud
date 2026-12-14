import VerifiedTalmud.Catalog

namespace Talmud.TribalMajorityTest
open Catalog
set_option autoImplicit false

def majority (p : Person) (n t : Nat) := p=«rabbi-meir» ∧ (n<t+t ∧ t≤n)

theorem minority (n t : Nat) (x : majority «rabbi-meir» n t) : n-t<t ∧ 0<t := by
  unfold majority at *
  grind

theorem exception (n t : Nat) (h : t≤n) : (¬(majority «rabbi-meir» n t) ↔ t≤n-t) ∧ (majority «rabbi-meir» n n ↔ n>0) := by
  unfold majority at *
  grind

end Talmud.TribalMajorityTest
