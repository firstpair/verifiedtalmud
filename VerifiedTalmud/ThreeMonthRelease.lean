import VerifiedTalmud.Catalog

namespace Talmud.ThreeMonthRelease
open Catalog

/- SOURCE: Yevamot 41b:8–10.
MODELING: Yose’s argument ties eligibility for release to present eligibility for levirate marriage. Use the three-month threshold in the question only. Doubtful cases are challenged separately. -/

def threeMonthRelease (p : Person) (months : Nat) (eligible : Prop) (release : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((months<3 → ¬eligible) ∧ (release → eligible))

theorem criterion (months : Nat) (eligible : Prop) (release : Prop) (h : threeMonthRelease «rabbi-yose-b-chalafta» months eligible release) (t : months<3) : ¬release := by
  unfold threeMonthRelease at *
  grind

theorem consequence (months : Nat) (eligible : Prop) (release : Prop) (h : threeMonthRelease «rabbi-yose-b-chalafta» months eligible release) (r : release) : 3≤months ∧ eligible := by
  unfold threeMonthRelease at *
  grind

end Talmud.ThreeMonthRelease
