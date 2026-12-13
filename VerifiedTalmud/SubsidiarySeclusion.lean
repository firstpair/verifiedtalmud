import VerifiedTalmud.Catalog

namespace Talmud.SubsidiarySeclusion
open Catalog

/- SOURCE: Yoma 2b:12.
MODELING: Ashi rejects imposing seclusion on an ancillary day when the principal festival does not require it. Limit dependence to this issue, without denying separate festival status in other respects. -/

def subsidiarySeclusion (p : Person) (ancillary : Prop) (principal : Prop) (eighth : Prop) := p=«rav-ashi» ∧ (ancillary → eighth → principal)

theorem criterion (ancillary : Prop) : subsidiarySeclusion «rav-ashi» ancillary False True ↔ ¬ancillary := by
  unfold subsidiarySeclusion at *
  grind

theorem consequence : subsidiarySeclusion «rav-ashi» True True True ∧ subsidiarySeclusion «rav-ashi» True True False := by
  unfold subsidiarySeclusion at *
  grind

end Talmud.SubsidiarySeclusion
