import VerifiedTalmud.Catalog

namespace Talmud.AlteredVine
open Catalog

/- SOURCE: Bekhorot 17a:19.
MODELING: Rav Ashi treats the fig support as an alteration and applies the unchanged requirement to wine. Eligibility here is only for libations. Model necessary conditions without granting sufficiency. -/

def analogy (p : Person) (trellis : Prop) (altered : Prop) (eligible : Prop) := p=«rav-ashi» ∧ (trellis → altered) ∧ (eligible → ¬altered)

theorem effectOfTheAnalogy (trellis : Prop) (altered : Prop) (eligible : Prop) : analogy «rav-ashi» trellis altered eligible → eligible → ¬trellis ∧ ¬altered := by
  unfold analogy at *
  grind

theorem converseFails  : analogy «rav-ashi» False False True ∧ analogy «rav-ashi» False False False := by
  unfold analogy at *
  grind

end Talmud.AlteredVine
