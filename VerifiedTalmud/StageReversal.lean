import VerifiedTalmud.Catalog

namespace Talmud.StageReversal
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 4:4:1–2.
MODELING: Read Rabbi’s qualification as limiting the restriction on changing an argument for acquittal. Use the two stages of discussion and final pronouncement. -/

def blocked (p : Person) capital previous (finalStage : Prop) :=
 (p=rabi ∧ (capital ∧ previous ∧ finalStage)) ∨ (p=«rabbi-yose-b-chanina» ∧ (capital ∧ previous))

theorem contrast capital previous (finalStage : Prop) : blocked «rabbi-yose-b-chanina» capital previous finalStage ∧ ¬blocked rabi capital previous finalStage ↔ capital ∧ previous ∧ ¬finalStage := by
  have ne : rabi ≠ «rabbi-yose-b-chanina» := by decide
  unfold blocked; grind

theorem intersection capital previous (finalStage : Prop) : ¬blocked rabi capital previous finalStage ∧ ¬blocked «rabbi-yose-b-chanina» capital previous finalStage ↔ ¬capital ∨ ¬previous := by
  have ne : rabi ≠ «rabbi-yose-b-chanina» := by decide
  unfold blocked; grind

end Talmud.StageReversal
