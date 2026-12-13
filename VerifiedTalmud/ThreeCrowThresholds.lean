import VerifiedTalmud.Catalog

namespace Talmud.ThreeCrowThresholds
open Catalog

/- SOURCE: Yoma 21a:2.
MODELING: Compare the baraita's three discrete points on the same count of an ordinary rooster's calls. Use the reported time thresholds, without evaluating the danger claim. -/

def first (p : Person) (calls : Nat) := p=«rabbi-sheila» ∧ 1≤calls

def second (p : Person) (calls : Nat) := p=«rabbi-yoshiah» ∧ 2≤calls

def third (calls : Nat) := 3≤calls

theorem singleDissentAtTheFirstCall (calls : Nat) : first «rabbi-sheila» calls ∧ ¬second «rabbi-yoshiah» calls ∧ ¬third calls ↔ calls=1 := by
  unfold first second third at *
  grind

theorem middlePosition (calls : Nat) : (first «rabbi-sheila» calls ∧ second «rabbi-yoshiah» calls ∧ ¬third calls ↔ calls=2) ∧ (2<calls → first «rabbi-sheila» calls ∧ second «rabbi-yoshiah» calls ∧ third calls) := by
  unfold first second third at *
  grind

end Talmud.ThreeCrowThresholds
