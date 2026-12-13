import VerifiedTalmud.Catalog

namespace Talmud.NeedleWetness
open Catalog

/- SOURCE: Sanhedrin 77b:13–14.
MODELING: In the ritual needle case contrast Rav's emended observation of moisture with knowing how it arrived. Limit the alternatives to direct wetting and dripping. -/

def finding (p : Person) (wet : Prop) (direct : Prop) (drip : Prop) := p=rav ∧ wet ∧ (direct ↔ ¬drip)

def certainty (wet : Prop) (direct : Prop) := wet → direct

theorem indeterminateCause (wet : Prop) (direct : Prop) (drip : Prop) : finding rav wet direct drip → finding rav wet True False ∧ finding rav wet False True := by
  unfold finding at *
  grind

theorem missingCondition (wet : Prop) (direct : Prop) (drip : Prop) : finding rav wet direct drip → (certainty wet direct ↔ ¬drip) := by
  unfold finding certainty at *
  grind

end Talmud.NeedleWetness
