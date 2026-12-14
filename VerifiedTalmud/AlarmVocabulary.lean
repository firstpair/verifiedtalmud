import VerifiedTalmud.Catalog

namespace Talmud.AlarmVocabulary
open Catalog

/- SOURCE: Taanit 14a:11–13.
MODELING: Compare the verbal and instrumental senses of the term for alarm. Limit to the two proposed readings of the Sabbath teaching. Distinguish the separate rule on purpose. -/

def choices (verbal : Prop) (horn : Prop) (alarm : Prop) := alarm → verbal ∨ horn

def contrast (verbal : Prop) (alarm : Prop) := alarm → ¬verbal

theorem sabbathInference (verbal : Prop) (horn : Prop) (alarm : Prop) : choices verbal horn alarm → alarm → ¬horn → verbal := by
  unfold choices at *
  grind

theorem noUniformContrast (verbal : Prop) (horn : Prop) (alarm : Prop) : choices verbal horn alarm → alarm → contrast verbal alarm → horn := by
  unfold choices contrast at *
  grind

end Talmud.AlarmVocabulary
