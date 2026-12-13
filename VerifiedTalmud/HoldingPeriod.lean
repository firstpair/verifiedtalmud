import VerifiedTalmud.Catalog

namespace Talmud.HoldingPeriod
open Catalog
set_option autoImplicit false

def openSale (court : Person) (months : Nat) (canBuy : Prop) :=
  court = «rabbi-yehoshua-b-hananyah» ∧ (¬canBuy ∨ 12 ≤ months)

theorem loss_priority (m : Nat) (c : Prop) :
    openSale «rabbi-yehoshua-b-hananyah» m c ∧ c ↔ 12 ≤ m ∧ c := by
  unfold openSale
  grind

theorem extension (m n : Nat) (c : Prop) :
    ¬openSale «rabbi-yehoshua-b-hananyah» m c ∧ openSale «rabbi-yehoshua-b-hananyah» (m+n) c ↔
      c ∧ m < 12 ∧ 12-m ≤ n := by
  unfold openSale
  grind

end Talmud.HoldingPeriod
