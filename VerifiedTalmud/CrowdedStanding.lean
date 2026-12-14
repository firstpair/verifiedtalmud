import VerifiedTalmud.Catalog

namespace Talmud.CrowdedStanding
open Catalog

/- SOURCE: Yoma 21a:3.
MODELING: Read Rav’s paradox conditionally using capacities for comfortable spacing in each posture, with the same crowd in the reported extended area. Do not estimate cubits per person. -/

def report (p : Person) (crowd : Nat) (standing : Nat) (bowing : Nat) := p=rav ∧ standing<crowd ∧ crowd≤bowing

theorem noFixedCapacity (crowd : Nat) (standing : Nat) (bowing : Nat) : report rav crowd standing bowing → standing+1≤bowing := by
  unfold report at *
  grind

theorem possibleCrowdSizes (crowd : Nat) (standing : Nat) (bowing : Nat) : report rav crowd standing bowing → ∀ d : Nat, report rav (standing+d) standing bowing ↔ 1≤d ∧ d≤bowing-standing := by
  unfold report at *
  grind

end Talmud.CrowdedStanding
