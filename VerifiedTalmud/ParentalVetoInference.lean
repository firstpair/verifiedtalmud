import VerifiedTalmud.Catalog

namespace Talmud.ParentalVetoInference
open Catalog

/- SOURCE: Ketubot 39b:7–8.
MODELING: Compare Rava's a fortiori argument from the earlier parental veto with Abaye's objection based on the man's ability to refuse. Test the objection as a hypothetical necessary condition, not a final ruling. -/

def transfer (p : Person) (baseline : Prop) (greater : Prop) (parentVeto : Prop) := p=rava ∧ (baseline ∧ greater → parentVeto)

def objection (p : Person) (mayRefuse : Prop) (parentVeto : Prop) := p=abaye ∧ (parentVeto → mayRefuse)

theorem countercondition (baseline : Prop) (greater : Prop) (mayRefuse : Prop) (parentVeto : Prop) : transfer rava baseline greater parentVeto → objection abaye mayRefuse parentVeto → baseline → greater → mayRefuse := by
  unfold transfer objection at *
  grind

theorem competingVerdicts (baseline : Prop) (greater : Prop) (mayRefuse : Prop) (parentVeto : Prop) : baseline → greater → ¬mayRefuse → (transfer rava baseline greater parentVeto ↔ ¬objection abaye mayRefuse parentVeto) := by
  unfold transfer objection at *
  grind

end Talmud.ParentalVetoInference
