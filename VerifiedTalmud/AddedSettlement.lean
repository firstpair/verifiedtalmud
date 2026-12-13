import VerifiedTalmud.Catalog

namespace Talmud.AddedSettlement
open Catalog
set_option autoImplicit false

def sumDue (p : Person) (b s n : Nat) := p=«rav-huna» ∧ n=b ∨ p=«rav-yehudah-b-yechezkel» ∧ n=b+s

theorem difference (b s x y : Nat) (a : sumDue «rav-huna» b s x) (c : sumDue «rav-yehudah-b-yechezkel» b s y) : y-x=s ∧ (x=y ↔ s=0) := by
  have distinct : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold sumDue at *
  grind

theorem recover (b s n : Nat) (a : sumDue «rav-yehudah-b-yechezkel» b s n) (x : b=100 ∨ b=200) (h : n<200) : b=100 ∧ s=n-100 := by
  have distinct : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold sumDue at *
  grind

end Talmud.AddedSettlement
