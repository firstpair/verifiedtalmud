import VerifiedTalmud.Catalog

namespace Talmud.FlockReadings
open Catalog
set_option autoImplicit false

def exemption (p : Person) (n : Nat) := p=«rav-yehudah-b-yechezkel» ∧ n≤2 ∨ p=«rav-huna» ∧ n≤1

theorem gap (n : Nat) : (exemption «rav-yehudah-b-yechezkel» n ∧ ¬exemption «rav-huna» n) ↔ n=2 := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rav-huna» := by decide
  unfold exemption at *
  grind

theorem shift (n : Nat) (x : 0<n) : (exemption «rav-yehudah-b-yechezkel» n ↔ exemption «rav-huna» (n-1)) := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rav-huna» := by decide
  unfold exemption at *
  grind

end Talmud.FlockReadings
