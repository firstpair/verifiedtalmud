import VerifiedTalmud.Catalog

namespace Talmud.ExactHundredRelaxation
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 1:3:16.
MODELING: Use Hiyya's local relaxation with a discrete scale and monotonicity, taking a hundred as the local minimum. Compare with more than a hundred elsewhere. -/

def here (p : Person) (amount : Nat) := p=«rabbi-chiyya» ∧ 100≤amount

def elsewhere (amount : Nat) := 100<amount

theorem uniqueException (amount : Nat) : ¬(here «rabbi-chiyya» amount ↔ elsewhere amount) ↔ amount=100 := by
  unfold here elsewhere at *
  grind

theorem topUpFromBelow (amount : Nat) (extra : Nat) : amount<100 → (here «rabbi-chiyya» (amount+extra) ∧ ¬elsewhere (amount+extra) ↔ extra=100-amount) := by
  unfold here elsewhere at *
  grind

end Talmud.ExactHundredRelaxation
