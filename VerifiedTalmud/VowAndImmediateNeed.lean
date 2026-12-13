import VerifiedTalmud.Catalog

namespace Talmud.VowAndImmediateNeed
open Catalog

/- SOURCE: Nedarim 65b:2–3.
MODELING: Model the objection's later communal provision against the reply that the first need may precede collection. Use Meir's positive counterfactual response as sufficient to permit. -/

def rule (p : Person) (regret : Prop) (release : Prop) := p=«rabbi-meir» ∧ (regret → release)

def timely (need : Nat) (collection : Nat) (aid : Prop) := aid ∧ collection≤need

theorem gapInTheObjection (need : Nat) (collection : Nat) (aid : Prop) : aid ∧ ¬timely need collection aid ↔ aid ∧ need<collection := by
  unfold timely at *
  grind

theorem effectOfRegret (need : Nat) (collection : Nat) (aid : Prop) (regret : Prop) (release : Prop) : rule «rabbi-meir» regret release → (¬timely need collection aid → regret) → need<collection → release := by
  unfold rule timely at *
  grind

end Talmud.VowAndImmediateNeed
