import VerifiedTalmud.Catalog

namespace Talmud.BetrothalPrecaution
open Catalog

/- SOURCE: Yevamot 51b:3–4.
MODELING: Use the suggested precaution as the sole added obstacle in the first woman’s case. Preserve Yohanan’s reading of Gamliel without drawing conclusions about unrelated acquisitions. -/

def reading (reporter teacher : Person) (f s : Prop) := reporter=«rabbi-yochanan-b-napacha» ∧ teacher=«rabban-gamliel» ∧ f ∧ ¬s

def precaution (firstBinding : Prop) (secondBinding : Prop) (risk : Prop) (firstPermitted : Prop) := firstPermitted ↔ firstBinding ∧ ¬secondBinding ∧ ¬risk

theorem reasonForRestraint (firstBinding : Prop) (secondBinding : Prop) (risk : Prop) (firstPermitted : Prop) : reading «rabbi-yochanan-b-napacha» «rabban-gamliel» firstBinding secondBinding → precaution firstBinding secondBinding risk firstPermitted → (¬firstPermitted ↔ risk) := by
  unfold reading precaution at *
  grind

theorem insufficientAcquisitionTest  : reading «rabbi-yochanan-b-napacha» «rabban-gamliel» True False ∧ precaution True False False True ∧ precaution True False True False := by
  unfold reading precaution at *
  grind

end Talmud.BetrothalPrecaution
