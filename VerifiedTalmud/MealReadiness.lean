import VerifiedTalmud.Catalog

namespace Talmud.MealReadiness
open Catalog

/- SOURCE: Eruvin 36b:1–2.
MODELING: Pappa’s objection retains daytime fitness even on a daybreak acquisition theory. Test two independent meal requirements in the proposed explanation. -/

def mealReadiness (p : Person) (readyBefore : Prop) (atBoundary : Prop) := p=«rav-pappa» ∧ (readyBefore ∧ atBoundary)

theorem criterion (readyBefore : Prop) (atBoundary : Prop) : atBoundary ∧ ¬mealReadiness «rav-pappa» readyBefore atBoundary ↔ atBoundary ∧ ¬readyBefore := by
  unfold mealReadiness at *
  grind

theorem consequence (readyBefore : Prop) (h : ¬readyBefore) : ¬mealReadiness «rav-pappa» readyBefore True ∧ ¬mealReadiness «rav-pappa» readyBefore False := by
  unfold mealReadiness at *
  grind

end Talmud.MealReadiness
