import VerifiedTalmud.Catalog

namespace Talmud.DoughCompletion
open Catalog
set_option autoImplicit false

def charge (p : Person) (s n : Nat) := p=«rav-pappa» ∧ s≤1 ∧ n+s=2

theorem sum (s n : Nat) (h : charge «rav-pappa» s n) : 1≤n ∧ n≤2 ∧ (n=2 ↔ s=0) := by
  unfold charge at *
  grind

theorem compare (s n t m : Nat) (a : charge «rav-pappa» s n) (b : charge «rav-pappa» t m) : (s<t ↔ m<n) ∧ (n=m ↔ s=t) := by
  unfold charge at *
  grind

end Talmud.DoughCompletion
