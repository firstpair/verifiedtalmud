import VerifiedTalmud.Catalog

namespace Talmud.ExpansiveCubits
open Catalog
set_option autoImplicit false

def fits (p : Person) (u e d : Nat) := (p=«rabbi-meir» ∧ d≤4*u+e) ∨ (p=«rabbi-yehudah-b-ilai» ∧ d≤4*u)

theorem subset (u e d : Nat) (k : fits «rabbi-yehudah-b-ilai» u e d) : fits «rabbi-meir» u e d ∧ d≤4*u := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold fits at *
  grind

theorem gap (u e d : Nat) : (fits «rabbi-meir» u e d ∧ ¬fits «rabbi-yehudah-b-ilai» u e d) ↔ 4*u<d ∧ d≤4*u+e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold fits at *
  grind

end Talmud.ExpansiveCubits
