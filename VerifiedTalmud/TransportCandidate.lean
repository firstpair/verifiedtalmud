import VerifiedTalmud.Catalog

namespace Talmud.TransportCandidate
open Catalog

/- SOURCE: Zevachim 14a:19–21.
MODELING: Ḥisda’s preliminary answer uses handover to priests as support for lay transport. Keep the inference from handover conditional and stop at Sheshet’s objection. -/

def transportCandidate (p : Person) (handover : Prop) (inference : Prop) (valid : Prop) := p=«rav-chisda» ∧ (handover → inference → valid)

theorem criterion (inference : Prop) : transportCandidate «rav-chisda» True inference False ↔ ¬inference := by
  unfold transportCandidate at *
  grind

theorem consequence : transportCandidate «rav-chisda» True False True ∧ transportCandidate «rav-chisda» True False False := by
  unfold transportCandidate at *
  grind

end Talmud.TransportCandidate
