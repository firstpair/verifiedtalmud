import VerifiedTalmud.Catalog

namespace Talmud.BetrothalGround
open Catalog

/- SOURCE: Sotah 44a:4–5.
MODELING: Limit the argument to liability on this ground and apprehension arising from an incurred offense. Model Rabbah's necessary condition without affirming liability after consummation. -/

def conditionRule (p : Person) (consummated : Prop) (liability : Prop) := p=«rabbah-b-nachmani» ∧ (liability → consummated)

def incurred (liability : Prop) (fear : Prop) := fear → liability

theorem beforeConsummation (consummated : Prop) (liability : Prop) (fear : Prop) : conditionRule «rabbah-b-nachmani» consummated liability → incurred liability fear → ¬consummated → ¬fear ∧ ¬liability := by
  unfold conditionRule incurred at *
  grind

theorem whatIsNotDecided (consummated : Prop) : consummated → ∀ b : Prop, conditionRule «rabbah-b-nachmani» consummated b ∧ incurred b b := by
  unfold conditionRule incurred at *
  grind

end Talmud.BetrothalGround
