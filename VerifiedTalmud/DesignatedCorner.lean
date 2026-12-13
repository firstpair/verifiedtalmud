import VerifiedTalmud.Catalog

namespace Talmud.DesignatedCorner
open Catalog

/- SOURCE: Beitzah 40a:10.
MODELING: Rav’s ordinary custody rule with the door bar treated as an allotted corner in the proposed reply. Test one destination. -/

def ordinary (p : Person) (hostReach : Prop) := p=rav ∧ hostReach

def resolved (designated : Prop) (hostReach : Prop) (ownerReach : Prop) := (designated ∧ ownerReach) ∨ (¬designated ∧ hostReach)

theorem exceptionGap (designated : Prop) (hostReach : Prop) (ownerReach : Prop) : ¬(ordinary rav hostReach ↔ resolved designated hostReach ownerReach) ↔ designated ∧ ¬(hostReach ↔ ownerReach) := by
  unfold ordinary resolved at *
  grind

theorem recoverDesignation (designated : Prop) (hostReach : Prop) (ownerReach : Prop) : ¬ordinary rav hostReach → (resolved designated hostReach ownerReach ↔ designated ∧ ownerReach) := by
  unfold ordinary resolved at *
  grind

end Talmud.DesignatedCorner
