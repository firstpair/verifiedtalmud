import VerifiedTalmud.Catalog

namespace Talmud.AnalogyLimitsReading
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:15:4.
MODELING: Compare Yose son of Hanina’s paired conditions for the analogy with adding the further judicial criterion drawn from another passage. -/

def localTest (p : Person) (inadvertent : Prop) (intentional : Prop) := p=«rabbi-yose-b-chanina» ∧ inadvertent ∧ intentional

def stronger (inadvertent : Prop) (intentional : Prop) (additional : Prop) := inadvertent ∧ intentional ∧ additional

theorem excessRestriction (inadvertent : Prop) (intentional : Prop) (additional : Prop) : localTest «rabbi-yose-b-chanina» inadvertent intentional ∧ ¬stronger inadvertent intentional additional ↔ inadvertent ∧ intentional ∧ ¬additional := by
  unfold localTest stronger at *
  grind

theorem residualEvidence (inadvertent : Prop) (intentional : Prop) (additional : Prop) : additional → (¬stronger inadvertent intentional additional ↔ ¬localTest «rabbi-yose-b-chanina» inadvertent intentional) := by
  unfold localTest stronger at *
  grind

end Talmud.AnalogyLimitsReading
