import VerifiedTalmud.Catalog

namespace Talmud.FurtherProof
open Catalog

/- SOURCE: Makkot 8a:1.
MODELING: The objection uses Yohanan’s report of Rabbi’s preference for vocalization. The reply invokes a second proof when a written-form argument is unavailable. -/

def supports (p : Person) (vocal : Prop) (written : Prop) (additional : Prop) := p=rabi ∧ ((¬vocal ∧ written) ∨ additional)

theorem neededAlternative (vocal : Prop) (written : Prop) (additional : Prop) : vocal → (supports rabi vocal written additional ↔ additional) := by
  unfold supports at *
  grind

theorem preferenceSensitivity (written : Prop) (additional : Prop) : supports rabi False written additional ∧ ¬supports rabi True written additional ↔ written ∧ ¬additional := by
  unfold supports at *
  grind

end Talmud.FurtherProof
