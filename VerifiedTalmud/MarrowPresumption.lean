import VerifiedTalmud.Catalog

namespace Talmud.MarrowPresumption
open Catalog
set_option autoImplicit false

def timing (p : Person) (o n b : Nat) := p=«rav-nahman-b-yitzhak» ∧ (o<n ∧ n<b)

theorem separate (o n b : Nat) (x : timing «rav-nahman-b-yitzhak» o n b) : o+2≤b ∧ ¬b≤n := by
  unfold timing at *
  grind

theorem margin (o n b k : Nat) (x : timing «rav-nahman-b-yitzhak» o n b) : timing «rav-nahman-b-yitzhak» o (n+k) b ↔ k<b-n := by
  unfold timing at *
  grind

end Talmud.MarrowPresumption
