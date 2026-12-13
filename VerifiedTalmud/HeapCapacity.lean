import VerifiedTalmud.Catalog

namespace Talmud.HeapCapacity
open Catalog
set_option autoImplicit false

def heap (p : Person) (h x q : Nat) := p=«shimon-bar-yochai» ∧ (q=30+10*h+x)

theorem replaceHeaps (h x q : Nat) (y : heap «shimon-bar-yochai» h x q) : heap «shimon-bar-yochai» 0 (10*h+x) q ∧ (q>30 ↔ h>0 ∨ x>0) := by
  unfold heap at *
  grind

theorem bound (h x q : Nat) (y : heap «shimon-bar-yochai» h x q) (r : x<10) : 10*h≤q-30 ∧ q-30<10*(h+1) := by
  unfold heap at *
  grind

end Talmud.HeapCapacity
