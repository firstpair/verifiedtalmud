import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 4:4:5. Zeira and others transmit the restriction on the dispute in 4:4:1.
MODEL: Previously discussed divorce delivery. Require clarity only after a change of subject on Judah's reading. No inference to unrelated deliveries.
-/
namespace Talmud.SubjectContinuity
open Catalog

def sufficient (who : Person) (explicitWords sameTopic : Prop) :=
  who = «rabbi-yose-b-chalafta» ∨ (who = «rabbi-yehudah-b-ilai» ∧ (explicitWords ∨ sameTopic))

theorem split (w s : Prop) : (sufficient «rabbi-yose-b-chalafta» w s ∧
    ¬ sufficient «rabbi-yehudah-b-ilai» w s) ↔ ¬ w ∧ ¬ s := by
  simp [sufficient, «rabbi-yose-b-chalafta», «rabbi-yehudah-b-ilai», not_or]

theorem restore (w s : Prop) (h : ¬ sufficient «rabbi-yehudah-b-ilai» w s) :
    sufficient «rabbi-yehudah-b-ilai» True s ∧ sufficient «rabbi-yehudah-b-ilai» w True ∧ ¬ s := by
  unfold sufficient at *
  grind

end Talmud.SubjectContinuity
