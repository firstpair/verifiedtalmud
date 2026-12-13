import VerifiedTalmud.Catalog

namespace Talmud.AutomaticSunset
open Catalog

/- SOURCE: Pesachim 90b:1–5.
MODELING: Rav distinguishes automatic sunset from pending immersion, and entrusting the required offerings to court from merely possessing them. Limit the test to these obstacles. -/

def automaticSunset (p : Person) (immersion : Prop) (offering : Prop) (entrusted : Prop) := p=rav ∧ (¬immersion ∧ (offering → entrusted))

theorem criterion (immersion : Prop) (offering : Prop) : automaticSunset rav immersion offering True ∧ ¬automaticSunset rav immersion offering False ↔ ¬immersion ∧ offering := by
  unfold automaticSunset at *
  grind

theorem consequence (entrusted : Prop) : ¬automaticSunset rav True True entrusted := by
  unfold automaticSunset at *
  grind

end Talmud.AutomaticSunset
