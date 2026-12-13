import VerifiedTalmud.Catalog

namespace Talmud.StorehouseDisagreement
open Catalog

/- SOURCE: Yoma 11a:7–8.
MODELING: In the two readings discussed before Rav Yehuda, the exemption connected to bathing would imply an ordinary obligation. The alternative denies it even for adornment. Test the ordinary barn and the cited adornment exception as separate uses. -/

def firstView (p : Person) (ordinary : Prop) (due : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (ordinary → due)

def barn (ordinary : Prop) (due : Prop) := ordinary → ¬due

def exception (adornment : Prop) (due : Prop) := adornment → due

theorem sameOrdinaryUse (ordinary : Prop) (due : Prop) : firstView «rav-yehudah-b-yechezkel» ordinary due ∧ barn ordinary due ↔ ¬ordinary := by
  unfold firstView barn at *
  grind

theorem separateUses (ordinary : Prop) (adornment : Prop) (due : Prop) : barn ordinary due → exception adornment due → adornment → due ∧ ¬ordinary := by
  unfold barn exception at *
  grind

end Talmud.StorehouseDisagreement
