import VerifiedTalmud.Catalog

namespace Talmud.LostKnowledge
open Catalog

/- SOURCE: Shabbat 68b:1–2.
MODELING: Compare Rav’s extension to never-taught cases with Johanan’s prior-knowledge requirement. Forgetting presupposes actual prior knowledge. -/

def extended (p : Person) (forgot : Prop) (neverLearned : Prop) (liable : Prop) := p=rav ∧ (liable ↔ forgot ∨ neverLearned)

def strictCase (p : Person) (forgot : Prop) (liable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (liable ↔ forgot)

theorem onlyNovelCases (forgot : Prop) (neverLearned : Prop) (liable : Prop) : ¬(extended rav forgot neverLearned liable ↔ strictCase «rabbi-yochanan-b-napacha» forgot liable) ↔ neverLearned ∧ ¬forgot := by
  unfold extended strictCase at *
  grind

theorem commonExemption (forgot : Prop) (neverLearned : Prop) (liable : Prop) : extended rav forgot neverLearned liable ∧ strictCase «rabbi-yochanan-b-napacha» forgot liable ∧ ¬liable ↔ ¬liable ∧ ¬forgot ∧ ¬neverLearned := by
  unfold extended strictCase at *
  grind

end Talmud.LostKnowledge
