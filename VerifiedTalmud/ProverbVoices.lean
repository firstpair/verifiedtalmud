import VerifiedTalmud.Catalog

namespace Talmud.ProverbVoices
open Catalog

/- SOURCE: Sanhedrin 44a:13.
MODELING: Rav applies the two halves to Moses and Joshua. Test the consequence of additionally treating these registers as exclusive for a single utterance. -/

def first (p : Person) (supplication : Prop) := p=«moses» ∧ supplication

def second (p : Person) (bold : Prop) := p=«joshua» ∧ bold

def exclusive (supplication : Prop) (bold : Prop) := ¬(supplication ∧ bold)

theorem separateUtterances (supplication : Prop) (bold : Prop) : exclusive supplication bold → first «moses» supplication → ¬second «joshua» bold := by
  unfold first second exclusive at *
  grind

theorem needExclusivity (supplication : Prop) (bold : Prop) : first «moses» supplication → second «joshua» bold → ¬exclusive supplication bold := by
  unfold first second exclusive at *
  grind

end Talmud.ProverbVoices
