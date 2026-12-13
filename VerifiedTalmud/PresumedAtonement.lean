import VerifiedTalmud.Catalog

namespace Talmud.PresumedAtonement
open Catalog

/- SOURCE: Yoma 87a:8.
MODELING: Judah haNasi’s general position as qualified here by deliberate reliance. Restrict to the contrast in this discussion. -/

def covers (p : Person) (relies : Prop) (repents : Prop) := p=rabi ∧ ((repents ∧ ¬relies) ∨ (¬repents ∧ ¬relies))

theorem repentanceInvariant (relies : Prop) (repents : Prop) : covers rabi relies repents ↔ covers rabi relies (¬repents) := by
  unfold covers at *
  grind

theorem discriminatingCountercase  : covers rabi False False ∧ ¬covers rabi True True := by
  unfold covers at *
  grind

end Talmud.PresumedAtonement
