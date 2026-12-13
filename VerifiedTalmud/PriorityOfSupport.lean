import VerifiedTalmud.Catalog

namespace Talmud.PriorityOfSupport
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 5:4:10.
MODELING: Read Rabbi Mana's objection to Rabbi Abun's doors as an opportunity-cost question. Hypothesize a fixed budget divided between doors and study, with a target cost for supporting learners. No amounts or binding priority are given in the story. -/

def spending (p : Person) (doors : Nat) (study : Nat) (budget : Nat) := p=«rabbi-abun-jerusalem» ∧ budget=doors+study

theorem recoverableShortfall (doors : Nat) (study : Nat) (budget : Nat) (need : Nat) : spending «rabbi-abun-jerusalem» doors study budget → study<need → (need≤budget ↔ need-study≤doors) := by
  unfold spending at *
  grind

theorem unavoidableShortfall (doors : Nat) (study : Nat) (budget : Nat) (need : Nat) : spending «rabbi-abun-jerusalem» doors study budget → budget<need → need-study=doors+(need-budget) ∧ doors<need-study := by
  unfold spending at *
  grind

end Talmud.PriorityOfSupport
