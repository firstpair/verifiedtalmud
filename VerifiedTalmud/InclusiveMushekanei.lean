import VerifiedTalmud.Catalog

namespace Talmud.InclusiveMushekanei
open Catalog

/- SOURCE: Kiddushin 71b:13.
MODELING: Samuel’s corrected Tigris boundary. Use coordinate order away from the interior with the town at the boundary coordinate. -/

def initial (place : Nat) (limit : Nat) := place<limit

def corrected (p : Person) (place : Nat) (limit : Nat) := p=«shmuel-(amora)» ∧ place≤limit

theorem uniqueChange (place : Nat) (limit : Nat) : corrected «shmuel-(amora)» place limit ∧ ¬initial place limit ↔ place=limit := by
  unfold initial corrected at *
  grind

theorem interiorStability (place : Nat) (limit : Nat) : corrected «shmuel-(amora)» (place+1) limit ↔ initial place limit := by
  unfold initial corrected at *
  grind

end Talmud.InclusiveMushekanei
