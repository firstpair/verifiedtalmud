import VerifiedTalmud.Catalog

namespace Talmud.SignatureTruncation
open Catalog
set_option autoImplicit false

def delegation (p : Person) (n s : Nat) := p=«rava» ∧ (s≤n ∧ 2≤s)

theorem omission (n s : Nat) (h : delegation «rava» n s) (k : s<n) : 3≤n ∧ n-s≤n-2 := by
  unfold delegation at *
  grind

theorem robust (n m : Nat) (h : 2≤n) (k : m≤n) : (delegation «rava» n (n-m) ↔ m≤n-2) := by
  unfold delegation at *
  grind

end Talmud.SignatureTruncation
