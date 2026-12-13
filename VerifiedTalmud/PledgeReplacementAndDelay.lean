import VerifiedTalmud.Catalog

namespace Talmud.PledgeReplacementAndDelay
open Catalog

/- SOURCE: Megillah 8a:4–5.
MODELING: Track replacement upon loss and the separate prohibition on delay. Late means an actual delay in a still outstanding offering. Treat the two tests as independent assessments. -/

def tests (vow : Prop) (lost : Prop) (late : Prop) (replace : Prop) (dueLate : Prop) := (replace ↔ vow ∧ lost) ∧ (dueLate ↔ late)

theorem kindsDiscernible (lost : Prop) (late : Prop) (replace : Prop) (dueLate : Prop) : tests True lost late replace dueLate → (¬tests False lost late replace dueLate ↔ lost) := by
  unfold tests at *
  grind

theorem delayCannotDecideResponsibility (vow : Prop) (lost : Prop) (late : Prop) (replace : Prop) (dueLate : Prop) : tests vow lost late replace dueLate → replace → vow ∧ lost ∧ tests vow lost True replace True ∧ tests vow lost False replace False := by
  unfold tests at *
  grind

end Talmud.PledgeReplacementAndDelay
