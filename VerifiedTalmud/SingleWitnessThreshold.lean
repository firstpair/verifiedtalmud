import VerifiedTalmud.Catalog

namespace Talmud.SingleWitnessThreshold
open Catalog

/- SOURCE: Shevuot 40a:9–10.
MODELING: Measure the claim in perutot. Use a separate parameter for the larger monetary minimum in the admission rule. Hold all nonmonetary conditions fixed. -/

def admission (p : Person) (claim : Nat) (minimum : Nat) := p=«shmuel-(amora)» ∧ minimum≤claim

def testimony (p : Person) (claim : Nat) := p=«shmuel-(amora)» ∧ 1≤claim

theorem preciseDifference (claim : Nat) (minimum : Nat) : testimony «shmuel-(amora)» claim ∧ ¬admission «shmuel-(amora)» claim minimum ↔ 0<claim ∧ claim<minimum := by
  unfold admission testimony at *
  grind

theorem firstSeparatingClaim (minimum : Nat) : (testimony «shmuel-(amora)» 1 ∧ ¬admission «shmuel-(amora)» 1 minimum ↔ 1<minimum) ∧ ¬testimony «shmuel-(amora)» 0 := by
  unfold admission testimony at *
  grind

end Talmud.SingleWitnessThreshold
