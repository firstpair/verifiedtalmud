import VerifiedTalmud.Catalog

namespace Talmud.MatchedPrecedent
open Catalog

/- SOURCE: Zevachim 69a:19–21.
MODELING: Shimi bar Ashi insists on an equally irregular precedent for an irregular target. Treat regular targets as outside this objection. Keep the subsequent challenge distinct. -/

def matchedPrecedent (p : Person) (irregularTarget : Prop) (irregularSource : Prop) := p=«rav-shimi-b-ashi» ∧ (irregularTarget → irregularSource)

theorem criterion (irregularTarget : Prop) (irregularSource : Prop) : ¬matchedPrecedent «rav-shimi-b-ashi» irregularTarget irregularSource ↔ irregularTarget ∧ ¬irregularSource := by
  unfold matchedPrecedent at *
  grind

theorem consequence (irregularTarget : Prop) (irregularSource : Prop) : matchedPrecedent «rav-shimi-b-ashi» irregularTarget irregularSource ∧ matchedPrecedent «rav-shimi-b-ashi» irregularSource irregularTarget ↔ (irregularTarget ↔ irregularSource) := by
  unfold matchedPrecedent at *
  grind

end Talmud.MatchedPrecedent
