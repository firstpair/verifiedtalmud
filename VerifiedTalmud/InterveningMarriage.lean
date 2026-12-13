import VerifiedTalmud.Catalog

namespace Talmud.InterveningMarriage
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 14:1:4.
MODELING: Use Hiyya's four combinations after actual divorce and remarriage. Hold other barriers fixed. Returned denotes lawful return to the first husband. No analogy to the subsequent report of mistaken death is assumed. -/

def cases (p : Person) (firstHearing : Prop) (secondHearing : Prop) (remarried : Prop) (returned : Prop) := p=«rabbi-chiyya» ∧ ((firstHearing ∧ secondHearing ∧ remarried → ¬returned) ∧ (firstHearing ∧ ¬secondHearing ∧ remarried → ¬returned) ∧ (¬firstHearing ∧ secondHearing ∧ remarried → ¬returned) ∧ (¬firstHearing ∧ ¬secondHearing ∧ remarried → ¬returned))

theorem uniformRestriction (firstHearing : Prop) (secondHearing : Prop) (remarried : Prop) (returned : Prop) : cases «rabbi-chiyya» firstHearing secondHearing remarried returned ↔ (remarried → ¬returned) := by
  unfold cases at *
  grind

theorem whyMixedCasesMatter (firstHearing : Prop) (secondHearing : Prop) (remarried : Prop) (returned : Prop) : (((firstHearing ↔ secondHearing) ∧ remarried → ¬returned) ∧ ¬cases «rabbi-chiyya» firstHearing secondHearing remarried returned) ↔ remarried ∧ returned ∧ ¬(firstHearing ↔ secondHearing) := by
  unfold cases at *
  grind

end Talmud.InterveningMarriage
