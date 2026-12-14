import VerifiedTalmud.Catalog

namespace Talmud.TrustedInformant
open Catalog

/- SOURCE: Ketubot 85a:12–13.
MODELING: Use Pappa's corrected example. Trusted means the sole support is a personally trusted report. Distinguish impairment from cancellation. -/

def corrected (p : Person) (trusted : Prop) (weaken : Prop) (cancel : Prop) := p=«rav-pappa» ∧ (trusted → weaken ∧ ¬cancel)

def strong (weaken : Prop) (cancel : Prop) := weaken → cancel

theorem forceOfCorrection (trusted : Prop) (weaken : Prop) (cancel : Prop) : corrected «rav-pappa» trusted weaken cancel → trusted → ¬strong weaken cancel := by
  unfold corrected strong at *
  grind

theorem evidenceLimit (trusted : Prop) (weaken : Prop) (cancel : Prop) : corrected «rav-pappa» trusted weaken cancel → strong weaken cancel → ¬trusted := by
  unfold corrected strong at *
  grind

end Talmud.TrustedInformant
