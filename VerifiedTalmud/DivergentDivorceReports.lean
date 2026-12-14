import VerifiedTalmud.Catalog

namespace Talmud.DivergentDivorceReports
open Catalog

/- SOURCE: Gittin 86b:6–7.
MODELING: Restrict the reconciliation of Rav’s reports to the remarriage setting in the question. Model children as the sole distinction for this proposal. -/

def ruling (p : Person) (children : Prop) (leaves : Prop) := p=rav ∧ (leaves ↔ ¬children)

theorem reportComparison (children : Prop) (leaves : Prop) : ruling rav children leaves → ∀ c l : Prop, ruling rav c l → (¬(leaves ↔ l) ↔ ¬(children ↔ c)) := by
  unfold ruling at *
  grind

theorem directionFixed (children : Prop) : ruling rav children True → ∀ c : Prop, ruling rav c False → ¬children ∧ c := by
  unfold ruling at *
  grind

end Talmud.DivergentDivorceReports
