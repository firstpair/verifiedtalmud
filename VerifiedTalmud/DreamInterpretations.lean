import VerifiedTalmud.Catalog

namespace Talmud.DreamInterpretations
open Catalog

/- SOURCE: Berakhot 57b:6.
MODELING: Read expectations associated with Ben Azzai and Ben Zoma as independent implications. They concern what to anticipate, not predicted events. -/

def firstReading (p : Person) (sawA : Prop) (piety : Prop) := p=«shimon-b-azzai» ∧ (sawA → piety)

def secondReading (p : Person) (sawZ : Prop) (wisdom : Prop) := p=«shimon-b-zoma» ∧ (sawZ → wisdom)

theorem differentExpectations (sawA : Prop) (sawZ : Prop) (piety : Prop) (wisdom : Prop) : firstReading «shimon-b-azzai» sawA piety → secondReading «shimon-b-zoma» sawZ wisdom → ¬(piety ↔ wisdom) → ¬(sawA ∧ sawZ) := by
  unfold firstReading secondReading at *
  grind

theorem identifyingAFigure (sawA : Prop) (sawZ : Prop) (piety : Prop) (wisdom : Prop) : firstReading «shimon-b-azzai» sawA piety → secondReading «shimon-b-zoma» sawZ wisdom → sawA ∨ sawZ → ¬wisdom → sawA ∧ piety ∧ ¬sawZ := by
  unfold firstReading secondReading at *
  grind

end Talmud.DreamInterpretations
