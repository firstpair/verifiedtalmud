import VerifiedTalmud.Catalog

namespace Talmud.PitchersAndGradient
open Catalog

/- SOURCE: Sukkah 52b:15–16.
MODELING: Test the comparison with the son of Marta by a hypothetical additive effort score. The text orders loads and gradients separately, without giving numerical conversion factors. -/

def facts (thighs : Nat) (pitchers : Nat) (ramp : Nat) (ladder : Nat) := pitchers<thighs ∧ ramp<ladder

def higher (thighs : Nat) (pitchers : Nat) (ramp : Nat) (ladder : Nat) := thighs+ramp<pitchers+ladder

theorem slopePremium (thighs : Nat) (pitchers : Nat) (ramp : Nat) (ladder : Nat) : facts thighs pitchers ramp ladder → (higher thighs pitchers ramp ladder ↔ thighs-pitchers<ladder-ramp) := by
  unfold facts higher at *
  grind

theorem exactBalance (thighs : Nat) (pitchers : Nat) (ramp : Nat) (ladder : Nat) : facts thighs pitchers ramp ladder → ladder-ramp=thighs-pitchers → ¬higher thighs pitchers ramp ladder ∧ thighs+ramp=pitchers+ladder := by
  unfold facts higher at *
  grind

end Talmud.PitchersAndGradient
