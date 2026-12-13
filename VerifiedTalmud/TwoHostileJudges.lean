import VerifiedTalmud.Catalog

namespace Talmud.TwoHostileJudges
open Catalog

/- SOURCE: Sanhedrin 29a:12.
MODELING: Under Yose son of Yehuda exclude simultaneous seating of two mutually hostile scholars. Treat all others as available and this as the only incompatibility. -/

def rule (p : Person) (both : Prop) (hostile : Prop) := p=«rabbi-yose-b-yehudah» ∧ (hostile → ¬both)

def capacity (judges : Nat) (available : Nat) (both : Prop) := 2≤judges ∧ available≤judges ∧ (available=judges → both)

theorem lossOfASeat (judges : Nat) (available : Nat) (both : Prop) (hostile : Prop) : rule «rabbi-yose-b-yehudah» both hostile → capacity judges available both → hostile → available+1≤judges := by
  unfold rule capacity at *
  grind

theorem minimumPool (judges : Nat) (available : Nat) (both : Prop) (hostile : Prop) : rule «rabbi-yose-b-yehudah» both hostile → capacity judges available both → hostile → 3≤available → 4≤judges := by
  unfold rule capacity at *
  grind

end Talmud.TwoHostileJudges
