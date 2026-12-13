import VerifiedTalmud.Catalog

namespace Talmud.ElijahDoubleRequest
open Catalog

/- SOURCE: Berakhot 6b:26–27.
MODELING: Distinguish Elijah's requested event from avoidance of a mistaken attribution. For this comparison a complete answer requires both the event and the absence of that explanation. -/

def full (p : Person) (event : Prop) (attribution : Prop) (answered : Prop) := p=«elijah» ∧ (answered ↔ event ∧ ¬attribution)

def simple (event : Prop) (answered : Prop) := answered ↔ event

theorem whenTheSecondRequestMatters (event : Prop) (attribution : Prop) (answered : Prop) : full «elijah» event attribution answered → (¬simple event answered ↔ event ∧ attribution) := by
  unfold full simple at *
  grind

theorem interpretingAnIncompleteAnswer (event : Prop) (attribution : Prop) (answered : Prop) : full «elijah» event attribution answered → ¬attribution → (¬answered ↔ ¬event) := by
  unfold full at *
  grind

end Talmud.ElijahDoubleRequest
