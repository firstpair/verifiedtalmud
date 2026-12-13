import VerifiedTalmud.Catalog

namespace Talmud.RestedWater
open Catalog
set_option autoImplicit false

def suitable (p : Person) (d n : Nat) (_o : Prop) := p=«rav-yehudah-b-yechezkel» ∧ d<n

theorem gap (d n : Nat) (o : Prop) : ¬(suitable «rav-yehudah-b-yechezkel» d n o ↔ o) ↔ (o ∧ n≤d ∨ ¬o ∧ d<n) := by
  unfold suitable at *
  grind

theorem wait (d n k : Nat) (o : Prop) (a : ¬suitable «rav-yehudah-b-yechezkel» d n o) : suitable «rav-yehudah-b-yechezkel» d (n+k) o ↔ d-n<k := by
  unfold suitable at *
  grind

end Talmud.RestedWater
