import VerifiedTalmud.Catalog

namespace Talmud.DialecticalQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 1:4:6.
MODELING: Johanan reads the question as testing the opponent’s refusal. Compare the inference that questioning implies the asker refuses with the dialectical explanation. -/

def literal (ownAllows : Prop) (question : Prop) := question → ¬ownAllows

def reply (p : Person) (ownAllows : Prop) (opponentAllows : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ownAllows ∧ ¬opponentAllows

theorem displacedPremise (ownAllows : Prop) (opponentAllows : Prop) (question : Prop) : reply «rabbi-yochanan-b-napacha» ownAllows opponentAllows → question → ¬literal ownAllows question ∧ ¬opponentAllows := by
  unfold literal reply at *
  grind

theorem mistakenAttribution (ownAllows : Prop) (opponentAllows : Prop) (question : Prop) : literal ownAllows question → question → ¬opponentAllows → ¬reply «rabbi-yochanan-b-napacha» ownAllows opponentAllows := by
  unfold literal reply at *
  grind

end Talmud.DialecticalQuestion
