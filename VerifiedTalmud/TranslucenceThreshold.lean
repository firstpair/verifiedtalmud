import VerifiedTalmud.Catalog

namespace Talmud.TranslucenceThreshold
open Catalog

/- SOURCE: Chullin 76b:1.
MODELING: Mar bar Rav Ashi gives a sufficient mark even without whiteness. Do not treat it as necessary. -/

def test (p : Person) (translucent : Prop) (qualifies : Prop) := p=«mar-b-rav-ashi» ∧ (translucent → qualifies)

def strictRule (white : Prop) (qualifies : Prop) := qualifies → white

theorem earlierMark (translucent : Prop) (white : Prop) (qualifies : Prop) : test «mar-b-rav-ashi» translucent qualifies → translucent → ¬white → ¬strictRule white qualifies := by
  unfold test strictRule at *
  grind

theorem negativeResult (translucent : Prop) (white : Prop) (qualifies : Prop) : test «mar-b-rav-ashi» translucent qualifies → strictRule white qualifies → ¬white → ¬translucent ∧ ¬qualifies := by
  unfold test strictRule at *
  grind

end Talmud.TranslucenceThreshold
