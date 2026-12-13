import VerifiedTalmud.Catalog

namespace Talmud.InterruptedReadingVerses
open Catalog

/- SOURCE: Berakhot 24b:19–21.
MODELING: Track applications of the rebuke and Rabbi Abbahu's reward verse to the same choice. The flags identify proof texts, not empirical effects. -/

def verses (p : Person) (stops : Prop) (rebuke : Prop) (reward : Prop) := p=«rabbi-abahu» ∧ (rebuke ↔ ¬stops) ∧ (reward ↔ stops)

theorem exhaustiveContrast (stops : Prop) (rebuke : Prop) (reward : Prop) : verses «rabbi-abahu» stops rebuke reward → (rebuke ∨ reward) ∧ ¬(rebuke ∧ reward) := by
  unfold verses at *
  grind

theorem identifyingInterruption (stops : Prop) (rebuke : Prop) (reward : Prop) : verses «rabbi-abahu» stops rebuke reward → ¬rebuke → stops ∧ reward := by
  unfold verses at *
  grind

end Talmud.InterruptedReadingVerses
