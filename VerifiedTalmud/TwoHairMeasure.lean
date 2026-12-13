import VerifiedTalmud.Catalog

namespace Talmud.TwoHairMeasure
open Catalog
set_option autoImplicit false

def measure (p : Person) (n : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (2≤n)

theorem combine (a b : Nat) (x : ¬ measure «rav-yehudah-b-yechezkel» a) (y : ¬ measure «rav-yehudah-b-yechezkel» b) : measure «rav-yehudah-b-yechezkel» (a+b) ↔ a=1 ∧ b=1 := by
  unfold measure at *
  grind

theorem least (n k : Nat) (x : ¬ measure «rav-yehudah-b-yechezkel» n) : measure «rav-yehudah-b-yechezkel» (n+k) ↔ 2-n≤k := by
  unfold measure at *
  grind

end Talmud.TwoHairMeasure
