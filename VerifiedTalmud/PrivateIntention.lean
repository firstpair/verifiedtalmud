import VerifiedTalmud.Catalog

namespace Talmud.PrivateIntention
open Catalog

/- SOURCE: Kiddushin 50a:5.
MODELING: Test Abaye’s proposed proof against a narrower response limited to defeating an express failed condition. Effective means efficacy through the private thought alone. -/

def general (p : Person) (thought : Prop) (effective : Prop) := p=abaye ∧ (thought → ¬effective)

def limited (explicitCondition : Prop) (thought : Prop) (effective : Prop) := thought ∧ explicitCondition → ¬effective

theorem evidenceLimit (explicitCondition : Prop) (thought : Prop) (effective : Prop) : explicitCondition → (general abaye thought effective ↔ limited explicitCondition thought effective) := by
  unfold general limited at *
  grind

theorem requiredCounterexample (explicitCondition : Prop) (thought : Prop) (effective : Prop) : limited explicitCondition thought effective ∧ ¬general abaye thought effective ↔ thought ∧ effective ∧ ¬explicitCondition := by
  unfold general limited at *
  grind

end Talmud.PrivateIntention
