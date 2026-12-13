import VerifiedTalmud.Catalog

namespace Talmud.MealNotice
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 7:7:1–2.
MODELING: Replacement of diminished food and addition for new residents both involve a credit of rights. Distinguish notice from the credit itself. The rodent example does not fix the ownership theory. -/

def mealNotice (loss : Prop) (newcomers : Prop) (credit : Prop) (notice : Prop) := (credit ↔ loss ∨ newcomers) ∧ (notice ↔ newcomers)

theorem criterion (loss : Prop) (newcomers : Prop) : mealNotice loss newcomers True False ↔ loss ∧ ¬newcomers := by
  unfold mealNotice at *
  grind

theorem consequence (loss : Prop) (newcomers : Prop) (credit : Prop) (notice : Prop) (h : mealNotice loss newcomers credit notice) (n : notice) : credit := by
  unfold mealNotice at *
  grind

end Talmud.MealNotice
