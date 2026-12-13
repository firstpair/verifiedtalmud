import VerifiedTalmud.Catalog

namespace Talmud.OnsetChallenge
open Catalog

/- SOURCE: Yevamot 110a:11–14.
MODELING: Rava proposes distinguishing an original condition from a later loss of hearing. Abaye challenges the original case. Keep the proposal conditional. -/

def onsetChallenge (p : Person) (fromStart : Prop) (requiresReading : Prop) := p=rava ∧ (fromStart ∨ ¬requiresReading)

theorem criterion (requiresReading : Prop) : onsetChallenge rava True requiresReading ∧ ¬onsetChallenge rava False requiresReading ↔ requiresReading := by
  unfold onsetChallenge at *
  grind

theorem consequence (requiresReading : Prop) : onsetChallenge rava True requiresReading ∧ (onsetChallenge rava False requiresReading ↔ ¬requiresReading) := by
  unfold onsetChallenge at *
  grind

end Talmud.OnsetChallenge
