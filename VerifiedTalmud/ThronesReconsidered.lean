import VerifiedTalmud.Catalog

namespace Talmud.ThronesReconsidered
open Catalog

/- SOURCE: Sanhedrin 38b:17–18.
MODELING: Model the three interpretations as alternatives for the pair. Functions means judgment and righteousness. David denotes a separate human recipient. -/

def initial (p : Person) (david : Prop) (functions : Prop) := p=Person.akiva ∧ david ∧ ¬functions

def reply (p : Person) (david : Prop) (functions : Prop) := p=«rabbi-yose-b-chalafta» ∧ functions ∧ ¬david

def later (p : Person) (david : Prop) (functions : Prop) := p=Person.akiva ∧ functions ∧ ¬david

def furniture (p : Person) (functions : Prop) (stool : Prop) := p=«rabbi-elazar-b-azaryah» ∧ stool ∧ ¬functions

theorem acceptanceEvidence (david : Prop) (functions : Prop) : later Person.akiva david functions → reply «rabbi-yose-b-chalafta» david functions ∧ ¬initial Person.akiva david functions := by
  unfold initial reply later at *
  grind

theorem distinguishingRejection (david : Prop) (functions : Prop) (stool : Prop) : initial Person.akiva david functions ∨ later Person.akiva david functions ∨ furniture «rabbi-elazar-b-azaryah» functions stool → ¬functions → ¬david → stool ∧ furniture «rabbi-elazar-b-azaryah» functions stool := by
  unfold initial later furniture at *
  grind

end Talmud.ThronesReconsidered
