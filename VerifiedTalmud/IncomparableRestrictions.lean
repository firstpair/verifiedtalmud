import VerifiedTalmud.Catalog

namespace Talmud.IncomparableRestrictions
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:1:3.
MODELING: Abun’s proposal and the reply considered on two dimensions. Stronger means retaining every listed restriction of the other. -/

def heave (p : Person) (outsider : Prop) (enclosure : Prop) := p=«rabbi-abun-jerusalem» ∧ outsider ∧ ¬enclosure

def tithe (outsider : Prop) (enclosure : Prop) := ¬outsider ∧ enclosure

def dominates (outsider : Prop) (enclosure : Prop) (otherX : Prop) (otherY : Prop) := (otherX → outsider) ∧ (otherY → enclosure)

theorem oneDirectionBlocked (outsider : Prop) (enclosure : Prop) (otherX : Prop) (otherY : Prop) : heave «rabbi-abun-jerusalem» outsider enclosure → tithe otherX otherY → ¬dominates outsider enclosure otherX otherY := by
  unfold heave tithe dominates at *
  grind

theorem reverseBlocked (outsider : Prop) (enclosure : Prop) (otherX : Prop) (otherY : Prop) : heave «rabbi-abun-jerusalem» outsider enclosure → tithe otherX otherY → ¬dominates otherX otherY outsider enclosure := by
  unfold heave tithe dominates at *
  grind

end Talmud.IncomparableRestrictions
