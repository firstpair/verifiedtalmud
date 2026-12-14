import VerifiedTalmud.Catalog

namespace Talmud.BrookAndMountain
open Catalog

/- SOURCE: Sukkah 33b:16–17.
MODELING: Compare habitat and shape readings with the express extension to mountain and field locations. All candidates are otherwise qualifying willows. -/

def extended (brook : Prop) (mountain : Prop) (field : Prop) := brook ∨ mountain ∨ field

theorem outlyingCases (brook : Prop) (mountain : Prop) (field : Prop) : extended brook mountain field ∧ ¬brook ↔ ¬brook ∧ (mountain ∨ field) := by
  unfold extended at *
  grind

theorem criterionShift (brook : Prop) (mountain : Prop) (field : Prop) (longLeaf : Prop) : (brook ↔ longLeaf) → (¬(extended brook mountain field ↔ longLeaf) ↔ ¬brook ∧ (mountain ∨ field)) := by
  unfold extended at *
  grind

end Talmud.BrookAndMountain
