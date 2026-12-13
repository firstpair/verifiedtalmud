import VerifiedTalmud.Catalog

namespace Talmud.TwoCollectionObstacles
open Catalog

/- SOURCE: Gittin 35a:12–14.
MODELING: Track the widow's two routes before Rabba bar Rav Huna. A refused collection attempt and Shmuel's consequence of presenting a claim in court are distinct. Contrast a hypothetical rule attaching loss only to successful collection. -/

def contract (p : Person) (petition : Prop) (blocked : Prop) := p=«rabbah-b-rav-huna» ∧ (petition → blocked)

def support (p : Person) (petition : Prop) (supported : Prop) := p=«shmuel-(amora)» ∧ (petition → ¬supported)

def bySuccess (petition : Prop) (blocked : Prop) (supported : Prop) := petition ∧ ¬blocked → ¬supported

theorem jointLoss (petition : Prop) (blocked : Prop) (supported : Prop) : contract «rabbah-b-rav-huna» petition blocked → support «shmuel-(amora)» petition supported → petition → blocked ∧ ¬supported := by
  unfold contract support at *
  grind

theorem effectOfTheTrigger (petition : Prop) (blocked : Prop) (supported : Prop) : contract «rabbah-b-rav-huna» petition blocked → (bySuccess petition blocked supported ∧ ¬support «shmuel-(amora)» petition supported ↔ petition ∧ supported) := by
  unfold contract support bySuccess at *
  grind

end Talmud.TwoCollectionObstacles
