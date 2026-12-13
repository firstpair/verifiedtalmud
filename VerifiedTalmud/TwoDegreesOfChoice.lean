import VerifiedTalmud.Catalog

namespace Talmud.TwoDegreesOfChoice
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:1:11.
MODELING: Represent Yohanan's comparison by a sufficient degree of preparation. For otherwise eligible acts the concession covers reaching adequacy, not a further increment. -/

def test (p : Person) (need : Nat) (extent : Nat) (allowOverride : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (allowOverride ↔ extent=need)

def shared (need : Nat) (extent : Nat) := extent≥need

theorem whenAdequacyFailsToDecide (need : Nat) (extent : Nat) (allowOverride : Prop) : test «rabbi-yochanan-b-napacha» need extent allowOverride → shared need extent → (¬allowOverride ↔ need<extent) := by
  unfold test shared at *
  grind

theorem criticalDifference (need : Nat) (extent : Nat) (allowOverride : Prop) : test «rabbi-yochanan-b-napacha» need extent allowOverride → ∀ n : Nat, test «rabbi-yochanan-b-napacha» n extent (¬allowOverride) → n≠need := by
  unfold test at *
  grind

end Talmud.TwoDegreesOfChoice
