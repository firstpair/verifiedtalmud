import VerifiedTalmud.Catalog

namespace Talmud.RevisedStations
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:3:1.
MODELING: Flags denote omissions attributable to the two offerings only. Compare Akiva’s initial rule with Ben Azzai’s correction, later adopted by Akiva. -/

def initial (p : Person) (musaf : Prop) (wood : Prop) (afternoon : Prop) (closing : Prop) := p=Person.akiva ∧ (afternoon ↔ wood) ∧ (closing ↔ musaf)

def revised (p : Person) (musaf : Prop) (wood : Prop) (afternoon : Prop) (closing : Prop) := p=«shimon-b-azzai» ∧ (afternoon ↔ musaf) ∧ (closing ↔ wood)

theorem invisibleReversal (musaf : Prop) (wood : Prop) (afternoon : Prop) (closing : Prop) : initial Person.akiva musaf wood afternoon closing → (revised «shimon-b-azzai» musaf wood afternoon closing ↔ (musaf ↔ wood)) := by
  unfold initial revised at *
  grind

theorem singleOmission (musaf : Prop) (wood : Prop) (afternoon : Prop) (closing : Prop) : revised «shimon-b-azzai» musaf wood afternoon closing → (afternoon ∧ ¬closing ↔ musaf ∧ ¬wood) := by
  unfold revised at *
  grind

end Talmud.RevisedStations
