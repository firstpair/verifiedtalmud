import VerifiedTalmud.Catalog

namespace Talmud.OrchardWaterRatio
open Catalog

/- SOURCE: Menachot 87a:10.
MODELING: Use the English reading of Rav Yosef's report as twice the usual water for the same wine volume. The abbreviated Aramaic ratio could instead be read directly against wine. Assume additive volumes. -/

def special (p : Person) (wine : Nat) (usual : Nat) (extra : Nat) (total : Nat) := p=«rav-yosef-b-chiyya» ∧ extra=2*usual ∧ total=wine+extra

theorem distinguishingDenominators (wine : Nat) (usual : Nat) (extra : Nat) (total : Nat) : special «rav-yosef-b-chiyya» wine usual extra total → (extra=2*wine ↔ usual=wine) := by
  unfold special at *
  grind

theorem doublingIsPartial (wine : Nat) (usual : Nat) (extra : Nat) (total : Nat) : special «rav-yosef-b-chiyya» wine usual extra total → 0<wine → 0<usual → wine+usual<total ∧ total+wine=2*(wine+usual) ∧ total<2*(wine+usual) := by
  unfold special at *
  grind

end Talmud.OrchardWaterRatio
