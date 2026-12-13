import VerifiedTalmud.Catalog

namespace Talmud.TrueVainOaths
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:8:9.
MODELING: Distinguish factual truth from vanity. Count the twenty-four southern councils in the report as distinct examples of the intersection, allowing a larger comparison population. No claim about other examples is assumed. -/

def population (trueCases : Nat) (vainCases : Nat) (both : Nat) (total : Nat) := 24≤both ∧ both≤trueCases ∧ both≤vainCases ∧ trueCases+vainCases≤total+both ∧ both≤total

theorem failureOfDisjointness (trueCases : Nat) (vainCases : Nat) (both : Nat) (total : Nat) : population trueCases vainCases both total → trueCases-both+24≤total ∧ vainCases-both+24≤total := by
  unfold population at *
  grind

theorem minimalPopulation (trueCases : Nat) (vainCases : Nat) (both : Nat) (total : Nat) : population trueCases vainCases both total → total=24 → both=24 ∧ trueCases=24 ∧ vainCases=24 := by
  unfold population at *
  grind

end Talmud.TrueVainOaths
