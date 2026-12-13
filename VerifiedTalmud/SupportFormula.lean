import VerifiedTalmud.Catalog

namespace Talmud.SupportFormula
open Catalog
set_option autoImplicit false

def effective (p : Person) (o d t : Nat) := (p=«rav-huna» ∧ o≤t) ∨ (p=«rav-yehudah-b-yechezkel» ∧ d≤t)

theorem gap (o d t : Nat) : (effective «rav-huna» o d t ∧ ¬effective «rav-yehudah-b-yechezkel» o d t) ↔ o≤t ∧ t<d := by
  have distinct : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold effective at *
  grind

theorem afterPayment (o d t : Nat) (k : o≤d) (h : effective «rav-yehudah-b-yechezkel» o d t) : effective «rav-huna» o d t ∧ d≤t := by
  have distinct : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold effective at *
  grind

end Talmud.SupportFormula
