import VerifiedTalmud.Catalog

namespace Talmud.TasteCountercase
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:1:11.
MODELING: Yohanan’s proposed necessary condition and the stated meat-in-milk counterexample. Do not treat acceptance of the objection as a final concession. -/

def rule (p : Person) (liable : Prop) (substance : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (liable → substance)

def limited (liable : Prop) (substance : Prop) (mixture : Prop) := liable ∧ ¬mixture → substance

theorem counterexample (liable : Prop) (substance : Prop) : liable → ¬substance → ¬rule «rabbi-yochanan-b-napacha» liable substance := by
  unfold rule at *
  grind

theorem scopeOfPossibleRepair (liable : Prop) (substance : Prop) (mixture : Prop) : limited liable substance mixture ∧ ¬rule «rabbi-yochanan-b-napacha» liable substance ↔ mixture ∧ liable ∧ ¬substance := by
  unfold rule limited at *
  grind

end Talmud.TasteCountercase
