import VerifiedTalmud.Catalog

namespace Talmud.MealAndBath
open Catalog

/- SOURCE: Taanit 30a:9.
MODELING: The first view forbids bathing in both meal settings. Rabbi Yishmael reports his father's one-way allowance whenever meat is allowed. Compare that implication with the first view without imputing its converse. -/

def meal (fastMeal : Prop) (meat : Prop) (wine : Prop) := (meat ↔ ¬fastMeal) ∧ (wine ↔ ¬fastMeal)

def reported (p : Person) (meat : Prop) (bath : Prop) := p=«rabbi-yose-b-chalafta» ∧ (meat → bath)

theorem conflictUnderABan (fastMeal : Prop) (meat : Prop) (wine : Prop) (bath : Prop) : meal fastMeal meat wine → ¬bath → (reported «rabbi-yose-b-chalafta» meat bath ↔ fastMeal) := by
  unfold meal reported at *
  grind

theorem underdeterminationOfBathing (fastMeal : Prop) (meat : Prop) (wine : Prop) : meal fastMeal meat wine → (reported «rabbi-yose-b-chalafta» meat True ∧ reported «rabbi-yose-b-chalafta» meat False ↔ ¬wine) := by
  unfold meal reported at *
  grind

end Talmud.MealAndBath
