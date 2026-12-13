import VerifiedTalmud.Catalog

namespace Talmud.AsymmetricRelease
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:10:1–2.
MODELING: The stronger prior marriage frees the other wife in the stated pair. The converse disqualifies without releasing. Distinguish release from a bar on union. -/

def asymmetricRelease (strong : Prop) (release : Prop) (barOnly : Prop) := (strong → release ∧ ¬barOnly) ∧ (¬strong → barOnly ∧ ¬release)

theorem criterion (strong : Prop) (release : Prop) (barOnly : Prop) (h : asymmetricRelease strong release barOnly) : release ↔ strong ∧ ¬barOnly := by
  unfold asymmetricRelease at *
  grind

theorem consequence (strong : Prop) (release : Prop) (barOnly : Prop) (h : asymmetricRelease strong release barOnly) : release ↔ ¬barOnly := by
  unfold asymmetricRelease at *
  grind

end Talmud.AsymmetricRelease
