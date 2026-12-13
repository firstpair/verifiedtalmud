import VerifiedTalmud.Catalog

namespace Talmud.NursingCondition
open Catalog
set_option autoImplicit false

def elapsed (p : Person) (explicitTwoYears : Prop) (age : Nat) :=
  24 ≤ age ∨ (p = «rabbi-yehudah-b-ilai» ∧ ¬explicitTwoYears ∧ 18 ≤ age)

theorem between (a : Nat) :
    elapsed «rabbi-yehudah-b-ilai» False a ∧ ¬elapsed «rabbi-yehudah-b-ilai» True a ↔ 18 ≤ a ∧ a < 24 := by
  unfold elapsed at *
  grind

theorem converge (a n : Nat) (h : elapsed «rabbi-yehudah-b-ilai» False a) :
    24-a ≤ 6 ∧ (elapsed «rabbi-yehudah-b-ilai» True (a+n) ↔ 24-a ≤ n) := by
  unfold elapsed at *
  grind

end Talmud.NursingCondition
