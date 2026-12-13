import VerifiedTalmud.Catalog

namespace Talmud.JerusalemDenarii
open Catalog

/- SOURCE: Avodah Zarah 52b:12–13.
MODELING: Abaye’s coin precedent and the answer distinguishing actual prior sacred use. Test only the two obstacles at issue, loss of sanctity and propriety of reuse. -/

def analogy (p : Person) (released : Prop) (used : Prop) := p=abaye ∧ (released ∧ ¬used)

theorem criterion (released : Prop) (used : Prop) (h : released) : ¬analogy abaye released used ↔ used := by
  unfold analogy at *
  grind

theorem consequence (released : Prop) : analogy abaye released False ∧ ¬analogy abaye released True ↔ released := by
  unfold analogy at *
  grind

end Talmud.JerusalemDenarii
