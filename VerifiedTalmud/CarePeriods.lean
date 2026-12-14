import VerifiedTalmud.Catalog

namespace Talmud.CarePeriods
open Catalog

/- SOURCE: Bava Metzia 69a:9–10.
MODELING: Count completed months in the absence of an express agreement. Model the right to resist division during the stated term, not division of profits. -/

def donkeys (p : Person) (months : Nat) := p=«sumkhos» ∧ months<18

def flock (p : Person) (months : Nat) := p=«sumkhos» ∧ months<24

theorem asymmetricInterval (months : Nat) : flock «sumkhos» months ∧ ¬donkeys «sumkhos» months ↔ 18≤months ∧ months<24 := by
  unfold donkeys flock at *
  grind

theorem remainingObligations (months : Nat) : donkeys «sumkhos» months → 24-months=(18-months)+6 := by
  unfold donkeys at *
  grind

end Talmud.CarePeriods
