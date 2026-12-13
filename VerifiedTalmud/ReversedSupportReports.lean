import VerifiedTalmud.Catalog

namespace Talmud.ReversedSupportReports
open Catalog

/- SOURCE: Ketubot 53b:5–7.
MODELING: Represent the two transmissions on sustenance after betrothal. Speaker flags mark supporting the claim by reasoning, not hearing a prior ruling. -/

def joseph (p : Person) (firstVersion : Prop) (josephSupports : Prop) := p=«rav-yosef-b-chiyya» ∧ (josephSupports ↔ ¬firstVersion)

def hisda (p : Person) (firstVersion : Prop) (hisdaSupports : Prop) := p=«rav-chisda» ∧ (hisdaSupports ↔ firstVersion)

theorem stableDisagreement (firstVersion : Prop) (josephSupports : Prop) (hisdaSupports : Prop) : joseph «rav-yosef-b-chiyya» firstVersion josephSupports → hisda «rav-chisda» firstVersion hisdaSupports → ¬(josephSupports ↔ hisdaSupports) := by
  unfold joseph hisda at *
  grind

theorem recoveringTheVariant (firstVersion : Prop) (josephSupports : Prop) (hisdaSupports : Prop) : joseph «rav-yosef-b-chiyya» firstVersion josephSupports → hisda «rav-chisda» firstVersion hisdaSupports → ¬hisdaSupports → ¬firstVersion ∧ josephSupports := by
  unfold joseph hisda at *
  grind

end Talmud.ReversedSupportReports
