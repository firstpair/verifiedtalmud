import VerifiedTalmud.Catalog

namespace Talmud.WellArrival
open Catalog

/- SOURCE: Sanhedrin 95a:16.
MODELING: Model the same-day inference for Abraham’s servant. Times from dawn are in arbitrary units. A minimum ordinary travel duration of one day is a conditional comparison only. -/

def journey (depart : Nat) (arrive : Nat) (span : Nat) := depart≤arrive ∧ arrive<span

theorem dayBound (depart : Nat) (arrive : Nat) (span : Nat) : journey depart arrive span → arrive-depart<span-depart := by
  unfold journey at *
  grind

theorem shorteningBound (depart : Nat) (arrive : Nat) (span : Nat) (ordinary : Nat) : journey depart arrive span → span≤ordinary → depart<ordinary-(arrive-depart) := by
  unfold journey at *
  grind

end Talmud.WellArrival
