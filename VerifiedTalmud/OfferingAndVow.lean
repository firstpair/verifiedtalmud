import VerifiedTalmud.Catalog

namespace Talmud.OfferingAndVow
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 4:6:8.
MODELING: Take the temporal order in Yose's proposed scriptural reason strictly. Compare only with reversing that order without attributing a specific converse to Yehuda. -/

def criterion (p : Person) (offering : Nat) (vow : Nat) := p=«rabbi-yose-b-chalafta» ∧ offering<vow

def reverseRule (offering : Nat) (vow : Nat) := vow<offering

theorem unsettledTie (offering : Nat) (vow : Nat) : ¬criterion «rabbi-yose-b-chalafta» offering vow ∧ ¬reverseRule offering vow ↔ offering=vow := by
  unfold criterion reverseRule at *
  grind

theorem preservingPriority (offering : Nat) (vow : Nat) : criterion «rabbi-yose-b-chalafta» offering vow → ∀ n : Nat, (criterion «rabbi-yose-b-chalafta» offering (vow-n) ↔ n<vow-offering) := by
  unfold criterion at *
  grind

end Talmud.OfferingAndVow
