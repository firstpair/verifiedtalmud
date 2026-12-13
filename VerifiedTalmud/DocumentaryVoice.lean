import VerifiedTalmud.Catalog

namespace Talmud.DocumentaryVoice
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:2:5.
MODELING: Compare Haggai's question on reversing the speaking party with the reply distinguishing a change in transaction language. Test only the two wording defects for otherwise valid documents. -/

def proposed (p : Person) (reversed : Prop) (changed : Prop) (valid : Prop) := p=«rabbi-haggai» ∧ (valid ↔ ¬reversed ∧ ¬changed)

def answer (changed : Prop) (valid : Prop) := valid ↔ ¬changed

theorem oppositePerspectives (reversed : Prop) (changed : Prop) (valid : Prop) : ¬(proposed «rabbi-haggai» reversed changed valid ↔ answer changed valid) ↔ reversed ∧ ¬changed := by
  unfold proposed answer at *
  grind

theorem whyRestoringVoiceMayFail (changed : Prop) (valid : Prop) : proposed «rabbi-haggai» False changed valid → ¬valid → changed ∧ answer changed valid := by
  unfold proposed answer at *
  grind

end Talmud.DocumentaryVoice
