import VerifiedTalmud.Catalog

namespace Talmud.CaesareaBulbs
open Catalog
set_option autoImplicit false

def majority (p : Person) (k n : Nat) := p=«rabbi-abahu» ∧ (k≤n ∧ 2*k>n)

theorem margin (k n : Nat) (x : majority «rabbi-abahu» k n) : k>n-k ∧ ¬majority «rabbi-abahu» (n-k) n := by
  unfold majority at *
  grind

theorem dilution (k n m : Nat) (x : majority «rabbi-abahu» k n) : majority «rabbi-abahu» k (n+m) ↔ m<k-(n-k) := by
  unfold majority at *
  grind

end Talmud.CaesareaBulbs
