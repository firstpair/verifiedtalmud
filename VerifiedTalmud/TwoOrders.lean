import VerifiedTalmud.Catalog

namespace Talmud.TwoOrders
open Catalog

/- SOURCE: Shabbat 88a:8.
MODELING: Interpret Hama's homily as matching two orders. Use separate integer positions within each example. No botanical regularity or equality of delays is assumed. -/

def parallelOrder (p : Person) (fruit : Nat) (leaves : Nat) (doing : Nat) (hearing : Nat) := p=«rabbi-hama-b-r-hanina» ∧ fruit<leaves ∧ doing<hearing

theorem commonAdvance (fruit : Nat) (leaves : Nat) (doing : Nat) (hearing : Nat) : parallelOrder «rabbi-hama-b-r-hanina» fruit leaves doing hearing → fruit+doing+2≤leaves+hearing := by
  unfold parallelOrder at *
  grind

theorem unequalGaps (fruit : Nat) (doing extra : Nat) : parallelOrder «rabbi-hama-b-r-hanina» fruit (fruit+1) doing (doing+1+extra) ∧ (doing+1+extra-doing=1 ↔ extra=0) := by
  unfold parallelOrder at *
  grind

end Talmud.TwoOrders
