import VerifiedTalmud.Catalog

namespace Talmud.FestivalChallenge
open Catalog

/- SOURCE: Ketubot 7a:5.
MODELING: Test the proposed unrestricted inference from festival need to other uses against Rav Pappi's incense objection. Incense permission is hypothetical. -/

def reported (p : Person) (festival : Prop) := p=rava ∧ festival

def transfer (festival : Prop) (need : Prop) (extendsBoth : Prop) (incense : Prop) := festival ∧ need ∧ extendsBoth → incense

theorem unrestrictedCost (festival : Prop) (need : Prop) (extendsBoth : Prop) (incense : Prop) : transfer festival need extendsBoth incense → need → ¬incense → reported rava festival → ¬extendsBoth := by
  unfold reported transfer at *
  grind

theorem limitOfObjection (festival : Prop) (need : Prop) (extendsBoth : Prop) (incense : Prop) : reported rava festival → ¬incense → (transfer festival need extendsBoth incense ↔ ¬need ∨ ¬extendsBoth) := by
  unfold reported transfer at *
  grind

end Talmud.FestivalChallenge
