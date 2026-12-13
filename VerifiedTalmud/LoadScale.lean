import VerifiedTalmud.Catalog

namespace Talmud.LoadScale
open Catalog
set_option autoImplicit false

def extra (p : Person) (k : Nat) (camel : Bool) := p=«rabbi-meir» ∧ (if camel then 6≤k else 3≤k)

theorem gap (k : Nat) : (extra «rabbi-meir» k false ∧ ¬extra «rabbi-meir» k true) ↔ 3≤k ∧ k<6 := by
  unfold extra at *
  grind

theorem scale (k : Nat) : extra «rabbi-meir» k false ↔ extra «rabbi-meir» (2*k) true := by
  unfold extra at *
  grind

end Talmud.LoadScale
