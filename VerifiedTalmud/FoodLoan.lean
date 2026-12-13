import VerifiedTalmud.Catalog

namespace Talmud.FoodLoan
open Catalog
set_option autoImplicit false

def repay (p : Person) (f b l : Nat) := p=«rav» ∧ l≤b ∧ b≤f

theorem bound (f b l : Nat) (a : repay «rav» f b l) : l≤f ∧ b-l≤f-l := by
  unfold repay at *
  grind

theorem room (f b l k : Nat) (a : repay «rav» f b l) : repay «rav» f (b+k) l ↔ k≤f-b := by
  unfold repay at *
  grind

end Talmud.FoodLoan
