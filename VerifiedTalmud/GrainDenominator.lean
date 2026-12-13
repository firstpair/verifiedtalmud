import VerifiedTalmud.Catalog

namespace Talmud.GrainDenominator
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 5:2:4.
MODELING: Compare the one-in-sixty and one-in-sixty-one descriptions in the question. Use a single grain unit and assume that the difference consists only of the listed residues. No verdict on excess is inferred. -/

def counts (gift : Nat) (measured : Nat) (residue : Nat) (whole : Nat) := 0<gift ∧ measured=60*gift ∧ whole=measured+residue ∧ whole=61*gift

theorem residualGrain (gift : Nat) (measured : Nat) (residue : Nat) (whole : Nat) : counts gift measured residue whole → residue=gift ∧ measured<whole := by
  unfold counts at *
  grind

theorem howMuchToAdd (gift : Nat) (measured : Nat) (residue : Nat) (whole : Nat) : counts gift measured residue whole → ∀ more : Nat, (whole≤60*(gift+more) ↔ residue≤60*more) := by
  unfold counts at *
  grind

end Talmud.GrainDenominator
