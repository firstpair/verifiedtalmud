import VerifiedTalmud.Catalog

namespace Talmud.MamarRemainder
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 5:2:1–3.
MODELING: After maamar a writ and a release answer different outstanding requirements. Compare remaining requirements on the two stated paths only, without deciding the later third-party question. -/

def mamarRemainder (writ : Prop) (release : Prop) (pendingWrit : Prop) (pendingRelease : Prop) := (pendingWrit ↔ ¬writ) ∧ (pendingRelease ↔ ¬release)

theorem criterion (writ : Prop) (release : Prop) : mamarRemainder writ release False True ↔ writ ∧ ¬release := by
  unfold mamarRemainder at *
  grind

theorem consequence (writ : Prop) (release : Prop) : mamarRemainder writ release True False ↔ ¬writ ∧ release := by
  unfold mamarRemainder at *
  grind

/- SOURCE: Jerusalem Talmud Yevamot 5:2:4.
MODELING: Abba bar Mamal's a fortiori argument transfers a preferred order to the case explicitly mentioning betrothal. Use his Jerusalem name form, without identifying other hearers. -/

def mamalOrder (p : Person) (prior : Prop) (explicit : Prop) (transfer : Prop) (early : Nat) (later : Nat) := p=«rebbi-abba-b-rebbi-mamal» ∧ ((prior → explicit → transfer) ∧ (transfer → early < later))

theorem mamalOrderCase (prior : Prop) (explicit : Prop) (transfer : Prop) (early : Nat) (later : Nat) (h : mamalOrder «rebbi-abba-b-rebbi-mamal» prior explicit transfer early later) (a : prior) (b : explicit) : early<later := by
  unfold mamalOrder at *
  grind

theorem mamalOrderResult (prior : Prop) (explicit : Prop) (transfer : Prop) (early : Nat) (later : Nat) (h : mamalOrder «rebbi-abba-b-rebbi-mamal» prior explicit transfer early later) (r : later≤early) : ¬(prior ∧ explicit) := by
  unfold mamalOrder at *
  grind

end Talmud.MamarRemainder
