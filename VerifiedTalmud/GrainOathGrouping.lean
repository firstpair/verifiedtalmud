import VerifiedTalmud.Catalog

namespace Talmud.GrainOathGrouping
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 5:3:4.
MODELING: Formalize the single count for Yudan of Cappadocia's three-grain utterance with the oath word at either end. Keep retrospective utterances outside the model. -/

def front (p : Person) (grains : Nat) (total : Nat) (initialWord : Prop) := p=«rebbi-yudan-from-kappadokia» ∧ initialWord ∧ grains=3 ∧ total=1

def back (p : Person) (grains : Nat) (total : Nat) (initialWord : Prop) := p=«rebbi-yudan-from-kappadokia» ∧ ¬initialWord ∧ grains=3 ∧ total=1

theorem countingError (grains : Nat) (total : Nat) (initialWord : Prop) : (front «rebbi-yudan-from-kappadokia» grains total initialWord ∨ back «rebbi-yudan-from-kappadokia» grains total initialWord) → grains-total=2 := by
  unfold front back at *
  grind

theorem noPositionInference (grains : Nat) (total : Nat) (initialWord : Prop) : (front «rebbi-yudan-from-kappadokia» grains total initialWord ∨ back «rebbi-yudan-from-kappadokia» grains total initialWord) → front «rebbi-yudan-from-kappadokia» grains total True ∧ back «rebbi-yudan-from-kappadokia» grains total False := by
  unfold front back at *
  grind

end Talmud.GrainOathGrouping
