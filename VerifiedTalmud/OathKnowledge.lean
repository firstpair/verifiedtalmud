import VerifiedTalmud.Catalog

namespace Talmud.OathKnowledge
open Catalog

/- SOURCE: Shevuot 31b:8.
MODELING: Track awareness of prohibition and the two possible definite judgments on the offering. The model records Rav's stated uncertainty case only. -/

def exampleCase (p : Person) (prohibited : Prop) (knowsDue : Prop) (knowsExempt : Prop) := p=rav ∧ prohibited ∧ ¬knowsDue ∧ ¬knowsExempt

def partialKnowledge (prohibited : Prop) (knowsDue : Prop) := prohibited ∧ ¬knowsDue

theorem missingDistinction (prohibited : Prop) (knowsDue : Prop) (knowsExempt : Prop) : partialKnowledge prohibited knowsDue ∧ ¬exampleCase rav prohibited knowsDue knowsExempt ↔ prohibited ∧ ¬knowsDue ∧ knowsExempt := by
  unfold exampleCase partialKnowledge at *
  grind

theorem resolvingDoubt (prohibited : Prop) (knowsDue : Prop) (knowsExempt : Prop) : exampleCase rav prohibited knowsDue knowsExempt → ∀ b : Prop, ¬exampleCase rav prohibited b (¬b) := by
  unfold exampleCase at *
  grind

end Talmud.OathKnowledge
