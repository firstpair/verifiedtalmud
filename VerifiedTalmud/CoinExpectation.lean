import VerifiedTalmud.Catalog

namespace Talmud.CoinExpectation
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 4:3:8.
MODELING: Jonah explains the gift by expecting that taking the coin back would prompt no objection. Accuracy and retrospective confirmation are separate. -/

def decision (p : Person) (expected : Prop) (gave : Prop) := p=«rabbi-yonah» ∧ gave ∧ expected

def accurate (expected : Prop) (objected : Prop) := expected ↔ ¬objected

theorem counterfactualObjection (expected : Prop) (gave : Prop) (objected : Prop) : decision «rabbi-yonah» expected gave → (¬accurate expected objected ↔ objected) := by
  unfold decision accurate at *
  grind

theorem noConverse (expected : Prop) (gave : Prop) (objected : Prop) : gave → ¬objected → (decision «rabbi-yonah» expected gave ↔ accurate expected objected) := by
  unfold decision accurate at *
  grind

end Talmud.CoinExpectation
