import VerifiedTalmud.Catalog

namespace Talmud.FlockSeason
open Catalog

/- SOURCE: Bekhorot 53b:15–16.
MODELING: In the sheep and goat case Rava preserves year separation. Each number denotes the tithe year of one flock. -/

def flockSeason (p : Person) (a : Nat) (b : Nat) := p=rava ∧ (a=b)

theorem criterion (a : Nat) (b : Nat) (k : Nat) : flockSeason rava (a+k) (b+k) ↔ flockSeason rava a b := by
  unfold flockSeason at *
  grind

theorem consequence (a : Nat) (b : Nat) (h : a≤b) (k : Nat) : flockSeason rava (a+k) b ↔ k=b-a := by
  unfold flockSeason at *
  grind

end Talmud.FlockSeason
