import VerifiedTalmud.Catalog

namespace Talmud.AdornmentObjection
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:11:3.
MODELING: Treat Akiva's objection to the elders as a conditional chain of possible consequences in the proposed case, not a universal claim about spouses. The two links are explicit hypotheses. -/

def challenge (p : Person) (restriction : Prop) (estrangement : Prop) (separation : Prop) := p=Person.akiva ∧ (restriction → estrangement) ∧ (estrangement → separation)

theorem preventingTheOutcome (restriction : Prop) (estrangement : Prop) (separation : Prop) : challenge Person.akiva restriction estrangement separation → ¬separation → ¬restriction ∧ ¬estrangement := by
  unfold challenge at *
  grind

theorem whichLinkIsNeeded (restriction : Prop) (estrangement : Prop) (separation : Prop) : restriction → ¬separation → ¬challenge Person.akiva restriction estrangement separation ∧ ((restriction → estrangement) ↔ ¬(estrangement → separation)) := by
  unfold challenge at *
  grind

end Talmud.AdornmentObjection
