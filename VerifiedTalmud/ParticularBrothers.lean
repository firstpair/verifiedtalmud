import VerifiedTalmud.Catalog

namespace Talmud.ParticularBrothers
open Catalog

/- SOURCE: Chullin 107b:20–21.
MODELING: Model the proposed exception by unwillingness to share, and Abaye's response as retaining the general restriction despite an unobservable distinction. Hold table conditions fixed. -/

def exceptional (related : Prop) (particular : Prop) (allowed : Prop) := allowed ↔ ¬related ∨ particular

def response (p : Person) (related : Prop) (allowed : Prop) := p=abaye ∧ (allowed ↔ ¬related)

theorem onlyDisputedPair (related : Prop) (particular : Prop) (allowed : Prop) : response abaye related allowed → (¬exceptional related particular allowed ↔ related ∧ particular) := by
  unfold exceptional response at *
  grind

theorem hiddenFactCannotChangeDecision (related : Prop) (allowed : Prop) : response abaye related allowed → ∀ d : Prop, response abaye related d → (allowed ↔ d) := by
  unfold response at *
  grind

end Talmud.ParticularBrothers
