import VerifiedTalmud.Catalog

namespace Talmud.DecisiveThird
open Catalog
set_option autoImplicit false

def accepted (p : Person) (m : Prop) (n : Nat) := (p=«rav-huna» ∧ m) ∨ (p=«rav-yehudah-b-yechezkel» ∧ 2*n>3)

theorem division (m : Prop) (n : Nat) : (accepted «rav-huna» m n ∧ ¬accepted «rav-yehudah-b-yechezkel» m n) ↔ m ∧ n≤1 := by
  have distinct : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold accepted at *
  grind

theorem middle (m : Prop) (n : Nat) (x : accepted «rav-huna» m n) (h : n=1) : ¬accepted «rav-yehudah-b-yechezkel» m n ∧ accepted «rav-yehudah-b-yechezkel» m (n+1) ∧ accepted «rav-huna» m (n+1) := by
  have distinct : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold accepted at *
  grind

end Talmud.DecisiveThird
