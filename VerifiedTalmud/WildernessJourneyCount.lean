import VerifiedTalmud.Catalog

namespace Talmud.WildernessJourneyCount
open Catalog

/- SOURCE: Rosh Hashanah 31a:13–19.
MODELING: In Yohanan's parallel, count the moves from the ark cover to the wilderness as ten. The ascent back to the resting place is described separately. The Sanhedrin itinerary has three explicit moves through Yavne here, with its continuation left unnamed. -/

def correspond (p : Person) (counted : Nat) (remaining : Nat) (trail : Nat) := p=«rabbi-yochanan-b-napacha» ∧ counted=10 ∧ trail=3+remaining ∧ trail=counted

theorem remainderBeyondYavne (counted : Nat) (remaining : Nat) (trail : Nat) : correspond «rabbi-yochanan-b-napacha» counted remaining trail → remaining=7 := by
  unfold correspond at *
  grind

theorem extendingTheComparison (counted : Nat) (remaining : Nat) (trail : Nat) (ascent : Nat) (n : Nat) : correspond «rabbi-yochanan-b-napacha» counted remaining trail → (3+n=counted+ascent ↔ n=7+ascent) := by
  unfold correspond at *
  grind

end Talmud.WildernessJourneyCount
