import VerifiedTalmud.Catalog

namespace Talmud.WageOrMealPrayer
open Catalog

/- SOURCE: Berakhot 16a:14–17.
MODELING: Compare the proposed common attribution to Gamliel under the English identification of which group says the abbreviated form. Restrict to the two payment arrangements. -/

def report (p : Person) (wages : Prop) (mealOnly : Prop) (abridged : Prop) := p=«rabban-gamliel» ∧ (wages → abridged) ∧ (mealOnly → ¬abridged)

theorem noDualAssignment (wages : Prop) (mealOnly : Prop) (abridged : Prop) : report «rabban-gamliel» wages mealOnly abridged → ¬(wages ∧ mealOnly) := by
  unfold report at *
  grind

theorem recoveringCompensation (wages : Prop) (mealOnly : Prop) (abridged : Prop) : report «rabban-gamliel» wages mealOnly abridged → wages ∨ mealOnly → (abridged ↔ wages) ∧ (¬abridged ↔ mealOnly) := by
  unfold report at *
  grind

end Talmud.WageOrMealPrayer
