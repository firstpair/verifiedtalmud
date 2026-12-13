import VerifiedTalmud.Catalog

namespace Talmud.BrokenBarrel
open Catalog

/- SOURCE: Shabbat 43a:4–5.
MODELING: Yosef explains Hisda in terms of making a vessel unavailable. The answer counts potential rectification of the untithed produce as preserving readiness. -/

def brokenBarrel (p : Person) (blocks : Prop) (usable : Prop) (correctable : Prop) := p=«rav-yosef-b-chiyya» ∧ (blocks ∧ ¬(usable ∨ correctable))

theorem criterion (blocks : Prop) (usable : Prop) : brokenBarrel «rav-yosef-b-chiyya» blocks usable False ∧ ¬brokenBarrel «rav-yosef-b-chiyya» blocks usable True ↔ blocks ∧ ¬usable := by
  unfold brokenBarrel at *
  grind

theorem consequence (blocks : Prop) (usable : Prop) (correctable : Prop) (h : blocks) : ¬brokenBarrel «rav-yosef-b-chiyya» blocks usable correctable ↔ usable ∨ correctable := by
  unfold brokenBarrel at *
  grind

end Talmud.BrokenBarrel
