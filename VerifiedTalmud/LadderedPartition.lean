import VerifiedTalmud.Catalog

namespace Talmud.LadderedPartition
open Catalog

/- SOURCE: Eruvin 60a:4.
MODELING: Shmuel’s laddered wall retains partition status. Compare counting actual openings only with treating ladder width also as open space, assuming additive widths. -/

def actual (p : Person) (breach : Nat) := p=«shmuel-(amora)» ∧ breach≤10

def combined (ladders : Nat) (breach : Nat) := breach+ladders≤10

theorem disputedWidth (ladders : Nat) (breach : Nat) : actual «shmuel-(amora)» breach → (¬combined ladders breach ↔ 10-breach<ladders) := by
  unfold actual combined at *
  grind

theorem fullyLined (ladders : Nat) : 10<ladders → actual «shmuel-(amora)» 0 ∧ ¬combined ladders 0 := by
  unfold actual combined at *
  grind

end Talmud.LadderedPartition
