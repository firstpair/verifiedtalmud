import VerifiedTalmud.Catalog

namespace Talmud.TwoConditionsForEndurance
open Catalog

/- SOURCE: Sotah 21b:3.
MODELING: Read Yose bar Hanina's image of standing bare and Yohanan's self-effacement as separate necessary conditions on enduring study. Compare the constraints and their conjunction without identifying the two images or asserting sufficiency. -/

def naked (p : Person) (endures : Prop) (bare : Prop) := p=«rabbi-yose-b-chanina» ∧ (endures → bare)

def nothing (p : Person) (endures : Prop) (selfEffacing : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (endures → selfEffacing)

theorem differentRestrictions (endures : Prop) (bare : Prop) (selfEffacing : Prop) : ¬(naked «rabbi-yose-b-chanina» endures bare ↔ nothing «rabbi-yochanan-b-napacha» endures selfEffacing) ↔ endures ∧ ¬(bare ↔ selfEffacing) := by
  unfold naked nothing at *
  grind

theorem failureUnderEitherCondition (endures : Prop) (bare : Prop) (selfEffacing : Prop) : naked «rabbi-yose-b-chanina» endures bare → nothing «rabbi-yochanan-b-napacha» endures selfEffacing → (¬bare ∨ ¬selfEffacing) → ¬endures := by
  unfold naked nothing at *
  grind

end Talmud.TwoConditionsForEndurance
