import VerifiedTalmud.Catalog

namespace Talmud.OrchardInference
open Catalog

/- SOURCE: Beitzah 25a:2–5.
MODELING: Two versions assign the rejected extension to different speakers. Hold the common confinement premise fixed and model Nahman’s objection using deliberate preparation or express designation. -/

def supported (p : Person) (confined action designated : Prop) := p=«rav-nachman-b-yaakov» ∧ confined ∧ (action ∨ designated)

theorem gap (c a d : Prop) : c ∧ ¬supported «rav-nachman-b-yaakov» c a d ↔ c ∧ ¬a ∧ ¬d := by
  unfold supported at *
  grind

theorem gain (c a : Prop) : supported «rav-nachman-b-yaakov» c a True ∧ ¬supported «rav-nachman-b-yaakov» c a False ↔ c ∧ ¬a := by
  unfold supported at *
  grind

end Talmud.OrchardInference
