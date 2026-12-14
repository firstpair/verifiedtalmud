import VerifiedTalmud.Catalog

namespace Talmud.GroundGap
open Catalog

/- SOURCE: Eruvin 16b:3.
MODELING: Assume the gap would ordinarily qualify. Model Rava's exception for the low gap traversable by kids, not a numerical threshold. -/

def rule (p : Person) (joins : Prop) (low : Prop) (passable : Prop) := p=rava ∧ (joins ↔ ¬(low ∧ passable))

theorem whatRefusalImplies (joins : Prop) (low : Prop) (passable : Prop) : rule rava joins low passable → ¬joins → low ∧ passable := by
  unfold rule at *
  grind

theorem heightSensitivity (joins : Prop) (low : Prop) (passable : Prop) : rule rava joins low passable → ∀ b : Prop, rule rava b (¬low) passable → (¬(joins ↔ b) ↔ passable) := by
  unfold rule at *
  grind

end Talmud.GroundGap
