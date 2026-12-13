import VerifiedTalmud.Catalog

namespace Talmud.HeapLocation
open Catalog
set_option autoImplicit false

def heap (p : Person) (n a : Nat) := p=«shimon-bar-yochai» ∧ (0<a ∧ a≤n)

theorem locations (n a : Nat) (x : heap «shimon-bar-yochai» n a) : (a<n ↔ 0<n-a) ∧ (n-a=0 ↔ a=n) := by
  unfold heap at *
  grind

theorem opposite (n a : Nat) (x : heap «shimon-bar-yochai» n a) : (a≤n-a ↔ a+a≤n) ∧ (n-a<a ↔ n<a+a) := by
  unfold heap at *
  grind

end Talmud.HeapLocation
