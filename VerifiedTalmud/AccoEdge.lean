import VerifiedTalmud.Catalog

namespace Talmud.AccoEdge
open Catalog
set_option autoImplicit false

def foreign (p : Person) (n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ n≥1 ∨ p=«rabbi-meir» ∧ n>1

theorem boundary (n : Nat) : (foreign «rabbi-yehudah-b-ilai» n ∧ ¬foreign «rabbi-meir» n) ↔ n=1 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold foreign at *
  grind

theorem shift (n : Nat) : (foreign «rabbi-yehudah-b-ilai» n ↔ foreign «rabbi-meir» (n+1)) ∧ (foreign «rabbi-meir» n → foreign «rabbi-yehudah-b-ilai» n) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold foreign at *
  grind

end Talmud.AccoEdge
