import VerifiedTalmud.Catalog

namespace Talmud.PietyAndAssurance
open Catalog

/- SOURCE: Berakhot 4a:14–15.
MODELING: Separate David's present self-assessment from certainty about future reward. Model possible intervening sin as the sole defeater in the proposed reconciliation. No historical assertion about later conduct. -/

def confidence (p : Person) (pious : Prop) (sinPossible : Prop) (assured : Prop) := p=«king-david» ∧ (assured ↔ pious ∧ ¬sinPossible)

theorem whenPietyAndUncertaintyCoexist (pious : Prop) (sinPossible : Prop) (assured : Prop) : confidence «king-david» pious sinPossible assured → (pious ∧ ¬assured ↔ pious ∧ sinPossible) := by
  unfold confidence at *
  grind

theorem uncertaintyWithoutAVerdict  : confidence «king-david» True True False ∧ confidence «king-david» False True False := by
  unfold confidence at *
  grind

end Talmud.PietyAndAssurance
