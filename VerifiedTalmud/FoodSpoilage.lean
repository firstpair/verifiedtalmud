import VerifiedTalmud.Catalog

namespace Talmud.FoodSpoilage
open Catalog

/- SOURCE: Shabbat 50b:7–8.
MODELING: Test a shared anti-waste explanation against Rav Sheshet's objection and Shmuel's bread permission. Limit to the proposed loss rationale. -/

def olives (p : Person) (olivesLost : Prop) (rule : Prop) := p=«rav-sheshet» ∧ rule ∧ olivesLost

def bread (p : Person) (breadLost : Prop) (rule : Prop) := p=«shmuel-(amora)» ∧ ¬(rule ∧ breadLost)

theorem reconciliationCondition (olivesLost : Prop) (breadLost : Prop) (rule : Prop) : olives «rav-sheshet» olivesLost rule ∧ bread «shmuel-(amora)» breadLost rule ↔ rule ∧ olivesLost ∧ ¬breadLost := by
  unfold olives bread at *
  grind

theorem falseParity (olivesLost : Prop) (breadLost : Prop) (rule : Prop) : (olivesLost ↔ breadLost) → ¬(olives «rav-sheshet» olivesLost rule ∧ bread «shmuel-(amora)» breadLost rule) := by
  unfold olives bread at *
  grind

end Talmud.FoodSpoilage
