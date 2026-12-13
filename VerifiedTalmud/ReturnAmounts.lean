import VerifiedTalmud.Catalog

namespace Talmud.ReturnAmounts
open Catalog
set_option autoImplicit false

def returnAmount (p : Person) (o e n : Nat) := (p=«rabbi-meir» ∧ e≤n) ∨ (p=«rabbi-yehudah-b-ilai» ∧ o≤n)

theorem gap (o e n : Nat) : (returnAmount «rabbi-yehudah-b-ilai» o e n ∧ ¬ returnAmount «rabbi-meir» o e n) ↔ o≤n ∧ n<e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold returnAmount at *
  grind

theorem mixed (o e n : Nat) (h : o≤e) : ((returnAmount «rabbi-yehudah-b-ilai» o e n ↔ o≤n) ∧ (returnAmount «rabbi-meir» o e n ↔ e≤n)) ∧ ((o≤n ∧ ¬(e≤n)) ↔ ¬(returnAmount «rabbi-meir» o e n ↔ returnAmount «rabbi-yehudah-b-ilai» o e n)) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold returnAmount at *
  grind

end Talmud.ReturnAmounts
