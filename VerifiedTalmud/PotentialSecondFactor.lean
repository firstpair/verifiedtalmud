import VerifiedTalmud.Catalog

namespace Talmud.PotentialSecondFactor
open Catalog

/- SOURCE: Menachot 79a:19–20.
MODELING: Compare Rabbi's independent permitting factors with the proposed explanation for Eleazar son of Shimon. Read readiness as a substitute only for the second factor in the cup example. -/

def eitherFactor (p : Person) (first : Prop) (second : Prop) := p=rabi ∧ (first ∨ second)

def readiness (p : Person) (first : Prop) (second : Prop) (ready : Prop) := p=«rabbi-elazar-b-shimon» ∧ first ∧ (second ∨ ready)

theorem distinguishingEvidence (first : Prop) (second : Prop) (ready : Prop) : first → (¬(eitherFactor rabi first second ↔ readiness «rabbi-elazar-b-shimon» first second ready) ↔ ¬second ∧ ¬ready) := by
  unfold eitherFactor readiness at *
  grind

theorem aSpilledCup (first : Prop) (second : Prop) (ready : Prop) : first → ¬second → (eitherFactor rabi first second ∧ readiness «rabbi-elazar-b-shimon» first second ready ↔ ready) := by
  unfold eitherFactor readiness at *
  grind

end Talmud.PotentialSecondFactor
