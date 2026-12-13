import VerifiedTalmud.Catalog

namespace Talmud.AntoninusFootwear
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:5:3.
MODELING: The footwear offered as evidence for Antoninus is also used by the God-fearing. Compare an inference requiring conversion with the weaker explanation permitting another group. Do not infer a historical chronology. -/

def narrow (p : Person) (converted : Prop) (wore : Prop) := p=«antoninus1» ∧ (wore → converted)

def wide (converted : Prop) (reverent : Prop) (wore : Prop) := wore → converted ∨ reverent

theorem counterreading (converted : Prop) (reverent : Prop) (wore : Prop) : wide converted reverent wore ∧ ¬narrow «antoninus1» converted wore ↔ wore ∧ reverent ∧ ¬converted := by
  unfold narrow wide at *
  grind

theorem missingPremise (converted : Prop) (reverent : Prop) (wore : Prop) : wide converted reverent wore → wore → ¬reverent → converted ∧ narrow «antoninus1» converted wore := by
  unfold narrow wide at *
  grind

end Talmud.AntoninusFootwear
