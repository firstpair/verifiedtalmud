import VerifiedTalmud.Catalog

namespace Talmud.CrownTestimony
open Catalog

/- SOURCE: Avodah Zarah 44a:17.
MODELING: Rav’s paired conditional about candidates from David’s house. Model the testimony within the stated tradition, not a historical succession test. -/

def testimony (p : Person) (suitable : Prop) (fits : Prop) := p=rav ∧ (suitable → fits) ∧ (¬suitable → ¬fits)

theorem recoverSuitability (suitable : Prop) (fits : Prop) : testimony rav suitable fits → (fits ↔ suitable) := by
  unfold testimony at *
  grind

theorem equalFit (suitable : Prop) (fits : Prop) (other : Prop) : testimony rav suitable fits → testimony rav other fits → (suitable ↔ other) := by
  unfold testimony at *
  grind

end Talmud.CrownTestimony
