import VerifiedTalmud.Catalog

namespace Talmud.CourtAttribution
open Catalog

/- SOURCE: Yevamot 91a:16–18.
MODELING: Shimon's cited baraita rejects the need for a writ in both court and witness cases. The proposed anonymous text distinguishes them. Test authorship on each observation separately. -/

def courtAttribution (p : Person) (courtWrit : Prop) (witnessWrit : Prop) := p=«shimon-bar-yochai» ∧ (¬courtWrit ∧ ¬witnessWrit)

theorem criterion (courtWrit : Prop) : courtAttribution «shimon-bar-yochai» courtWrit False ↔ ¬courtWrit := by
  unfold courtAttribution at *
  grind

theorem consequence : ¬courtAttribution «shimon-bar-yochai» True False ∧ courtAttribution «shimon-bar-yochai» False False := by
  unfold courtAttribution at *
  grind

end Talmud.CourtAttribution
