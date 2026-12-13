import VerifiedTalmud.Catalog

namespace Talmud.AbsentOccupants
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 8:5:1.
MODELING: Use the Hebrew text, which separates Judah’s negative ruling from Yose’s distinction. The English conflates them. Restrict to going to another town. The same-town example about a daughter is outside this contrast. -/

def bars (p : Person) (israel : Prop) :=
  p = «rabbi-meir» ∨ (p = «rabbi-yose-b-chalafta» ∧ ¬israel)

theorem aligns (i : Prop) :
    (bars «rabbi-yose-b-chalafta» i ↔ bars «rabbi-meir» i) ↔ ¬i := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  simp [bars,h]

theorem opposite (i : Prop) :
    (bars «rabbi-yose-b-chalafta» i ↔ bars «rabbi-yehudah-b-ilai» i) ↔ i := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  have a : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  have b : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [bars,h,a,b]

theorem identify (p : Person) :
    (bars p False ∧ ¬bars p True) ↔ p = «rabbi-yose-b-chalafta» := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold bars
  grind

end Talmud.AbsentOccupants
