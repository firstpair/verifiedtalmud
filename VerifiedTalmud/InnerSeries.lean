import VerifiedTalmud.Catalog

namespace Talmud.InnerSeries
open Catalog
set_option autoImplicit false

def enough (p : Person) (n k : Nat) := p=«rabbi-meir» ∧ 0<k ∧ k≤n

theorem split (n k : Nat) : enough «rabbi-meir» n k ∧ k≠n ↔ 0<k ∧ k<n := by
  unfold enough at *
  grind

theorem three (k : Nat) : enough «rabbi-meir» 3 k ∧ k≠3 ↔ k=1 ∨ k=2 := by
  unfold enough at *
  grind

end Talmud.InnerSeries
