import VerifiedTalmud.Catalog

namespace Talmud.FestivalDoubtResolution
open Catalog

/- SOURCE: Beitzah 24b:1–4.
MODELING: Assume disjoint certainty of capture before the festival and certainty on it. Compare the inferred permission in doubt with the resolution adopted in Shmuel's report. -/

def lenient (festival : Prop) := ¬festival

def decision (p : Person) (prior : Prop) := p=«shmuel-(amora)» ∧ prior

theorem doubtSingledOut (prior : Prop) (festival : Prop) : lenient festival ∧ ¬decision «shmuel-(amora)» prior ↔ ¬festival ∧ ¬prior := by
  unfold lenient decision at *
  grind

theorem resolvedEvidence (prior : Prop) (festival : Prop) : (prior ↔ ¬festival) → (lenient festival ↔ decision «shmuel-(amora)» prior) := by
  unfold lenient decision at *
  grind

end Talmud.FestivalDoubtResolution
