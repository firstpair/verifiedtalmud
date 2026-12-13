import VerifiedTalmud.Catalog

namespace Talmud.ParableOfProvision
open Catalog

/- SOURCE: Berakhot 32a:11.
MODELING: Read Yohanan's rhetorical question conditionally as a sufficient conjunction within this parable only. Preparation includes feeding and dressing. No universal behavioral law follows. -/

def parable (p : Person) (prepared : Prop) (money : Prop) (place : Prop) (failure : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (prepared ∧ money ∧ place → failure)

theorem whichConditionIsMissing (prepared : Prop) (money : Prop) (place : Prop) (failure : Prop) : parable «rabbi-yochanan-b-napacha» prepared money place failure → prepared → place → ¬failure → ¬money := by
  unfold parable at *
  grind

theorem noNecessityFollows (prepared : Prop) (failure : Prop) : prepared → failure → parable «rabbi-yochanan-b-napacha» prepared False True failure ∧ parable «rabbi-yochanan-b-napacha» prepared True False failure := by
  unfold parable at *
  grind

end Talmud.ParableOfProvision
