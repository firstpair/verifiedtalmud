import VerifiedTalmud.Catalog

namespace Talmud.ScrollWageLoss
open Catalog

/- SOURCE: Gittin 54b:14–15.
MODELING: Follow the ruling in the buyer-possession case. Distinguish the wage attributable to sacred names from the rest of the scribe's wage. The payment issue does not decide the buyer's scroll status. -/

def limited (p : Person) (namesFee : Nat) (lost : Nat) := p=«rabbi-yirmeyah» ∧ lost=namesFee

def whole (namesFee : Nat) (otherFee : Nat) (lost : Nat) := lost=namesFee+otherFee

theorem whenTheQuestionMatters (namesFee : Nat) (otherFee : Nat) (lost : Nat) : whole namesFee otherFee lost → (limited «rabbi-yirmeyah» namesFee lost ↔ otherFee=0) := by
  unfold limited whole at *
  grind

theorem sourceOfExcess (namesFee : Nat) (otherFee : Nat) (lost : Nat) : whole namesFee otherFee lost → (2*namesFee<lost ↔ namesFee<otherFee) := by
  unfold whole at *
  grind

end Talmud.ScrollWageLoss
