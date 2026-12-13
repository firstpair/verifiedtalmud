import VerifiedTalmud.Catalog

namespace Talmud.ShepherdAndTown
open Catalog

/- SOURCE: Yoma 83b:11.
MODELING: Compare Yehuda's rhetorical reply with Yose's objection by counting distinct people contributing. Assume one shepherd and a disjoint set of town donors. The passage supplies no town size or monetary costs. -/

def contrast (p : Person) (donors : Nat) (firstBurden : Nat) (secondBurden : Nat) (total : Nat) := p=«rabbi-yehudah-b-ilai» ∧ firstBurden=1 ∧ secondBurden=donors ∧ total=firstBurden+secondBurden

theorem whenTheComparisonIsStrict (donors : Nat) (firstBurden : Nat) (secondBurden : Nat) (total : Nat) : contrast «rabbi-yehudah-b-ilai» donors firstBurden secondBurden total → (firstBurden<secondBurden ↔ 2≤donors) := by
  unfold contrast at *
  grind

theorem distributionAcrossThePair (donors : Nat) (firstBurden : Nat) (secondBurden : Nat) (total : Nat) : contrast «rabbi-yehudah-b-ilai» donors firstBurden secondBurden total → 3≤total → total<2*secondBurden ∧ total-secondBurden=1 := by
  unfold contrast at *
  grind

end Talmud.ShepherdAndTown
