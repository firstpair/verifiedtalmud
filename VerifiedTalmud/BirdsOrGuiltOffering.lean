import VerifiedTalmud.Catalog

namespace Talmud.BirdsOrGuiltOffering
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 1:1:9.
MODELING: Compare the opening dispute on birds with the closing interpretation of a guilt-offering pledge. Limit comparison to exactly one formula, irrespective of the differing rationales. -/

def meir (p : Person) (birds : Prop) (guilt : Prop) (nazir : Prop) := p=«rabbi-meir» ∧ (nazir ↔ birds ∨ guilt)

def sages (guilt : Prop) (nazir : Prop) := nazir ↔ guilt

theorem genuineDiscriminator (birds : Prop) (guilt : Prop) (nazir : Prop) : ¬(birds ↔ guilt) → meir «rabbi-meir» birds guilt nazir → (¬sages guilt nazir ↔ birds) := by
  unfold meir sages at *
  grind

theorem sharedClassification (birds : Prop) (guilt : Prop) (nazir : Prop) : ¬(birds ↔ guilt) → meir «rabbi-meir» birds guilt nazir → sages guilt nazir → guilt ∧ nazir ∧ ¬birds := by
  unfold meir sages at *
  grind

end Talmud.BirdsOrGuiltOffering
