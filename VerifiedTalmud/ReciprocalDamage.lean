import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalDamage
open Catalog

/- SOURCE: Bava Batra 18b:7–9.
MODELING: Yose counters on the Rabbis’ own premise. Compare mutual harm with their one-directional analysis without confusing this with his own allocation of responsibility. -/

def reciprocal (p : Person) (outgoing : Prop) (incoming : Prop) := p=«rabbi-yose-b-chalafta» ∧ (outgoing ∧ incoming)

theorem criterion (outgoing : Prop) (incoming : Prop) (h : outgoing) : ¬reciprocal «rabbi-yose-b-chalafta» outgoing incoming ↔ ¬incoming := by
  unfold reciprocal at *
  grind

theorem consequence (outgoing : Prop) (incoming : Prop) : reciprocal «rabbi-yose-b-chalafta» outgoing incoming ↔ reciprocal «rabbi-yose-b-chalafta» incoming outgoing := by
  unfold reciprocal at *
  grind

end Talmud.ReciprocalDamage
