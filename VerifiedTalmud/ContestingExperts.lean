import VerifiedTalmud.Catalog

namespace Talmud.ContestingExperts
open Catalog

/- SOURCE: Sanhedrin 23a:17–19.
MODELING: Compare Yohanan’s interpretation with the challenge drawn from the later clause. Refusal means rejection on bare preference in the stated settings, without proof of kinship. -/

def restricted (p : Person) (lay : Prop) (expert : Prop) (refusal : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (refusal ↔ lay ∧ ¬expert)

def challenge (p : Person) (expert : Prop) (refusal : Prop) := p=«rabbi-meir» ∧ (expert → refusal)

theorem pointOfConflict (lay : Prop) (expert : Prop) (refusal : Prop) : restricted «rabbi-yochanan-b-napacha» lay expert refusal → (challenge «rabbi-meir» expert refusal ↔ ¬expert) := by
  unfold restricted challenge at *
  grind

theorem residualInference (lay : Prop) (expert : Prop) (refusal : Prop) : restricted «rabbi-yochanan-b-napacha» lay expert refusal → challenge «rabbi-meir» expert refusal → ¬refusal → ¬lay ∧ ¬expert := by
  unfold restricted challenge at *
  grind

end Talmud.ContestingExperts
