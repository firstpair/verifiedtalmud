import VerifiedTalmud.Catalog

namespace Talmud.RebukeAndDelay
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:1:3.
MODELING: Compare Rabbi's reading of the delayed offerings as figurative attribution with the argument that a literal grave offense would occasion a corresponding rebuke. -/

def delayReading (p : Person) (delay : Prop) (figurative : Prop) := p=rabi ∧ delay ∧ (delay → figurative)

def priority (grave : Prop) (rebuke : Prop) := grave → rebuke

theorem compatibleExplanation (delay : Prop) (figurative : Prop) (grave : Prop) (rebuke : Prop) : delayReading rabi delay figurative → priority grave rebuke → ¬rebuke → figurative ∧ ¬grave := by
  unfold delayReading priority at *
  grind

theorem costOfLiteralReading (delay : Prop) (figurative : Prop) (grave : Prop) (rebuke : Prop) : delayReading rabi delay figurative → ¬rebuke → (¬priority grave rebuke ↔ grave) := by
  unfold delayReading priority at *
  grind

end Talmud.RebukeAndDelay
