import VerifiedTalmud.Catalog

namespace Talmud.ExemptionAnalogy
open Catalog

/- SOURCE: Shabbat 107a:2.
MODELING: Use Nahman bar Yitzhak’s second version. The parallel is assumed to transfer permission from locking one’s house. Bare exemption is silent on that premise. -/

def argument (p : Person) (exempt : Prop) (permitted : Prop) (parallel : Prop) (lockPermitted : Prop) := p=«rav-nahman-b-yitzhak» ∧ exempt ∧ (parallel → (lockPermitted → permitted))

theorem objectionCost (exempt : Prop) (permitted : Prop) (parallel : Prop) (lockPermitted : Prop) : argument «rav-nahman-b-yitzhak» exempt permitted parallel lockPermitted → lockPermitted → ¬permitted → ¬parallel := by
  unfold argument at *
  grind

theorem exemptionAlone (exempt : Prop) (permitted : Prop) (parallel : Prop) (lockPermitted : Prop) : exempt → ¬permitted → (argument «rav-nahman-b-yitzhak» exempt permitted parallel lockPermitted ↔ ¬parallel ∨ ¬lockPermitted) := by
  unfold argument at *
  grind

end Talmud.ExemptionAnalogy
