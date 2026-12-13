import VerifiedTalmud.Catalog

namespace Talmud.BirdFormula
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 1:1:1.
MODELING: Compare the shared substitute expressions with Meir’s inclusion of the disputed bird formula. Variables denote grounds for the classification. -/

def meir (p : Person) (common : Prop) (birds : Prop) := p=«rabbi-meir» ∧ (common ∨ birds)

def sages (common : Prop) := common

theorem independentForce (common : Prop) (birds : Prop) : meir «rabbi-meir» common birds ∧ ¬sages common ↔ birds ∧ ¬common := by
  unfold meir sages at *
  grind

theorem disputedPhraseAbsent (common : Prop) (birds : Prop) : ¬meir «rabbi-meir» common birds ↔ ¬sages common ∧ ¬birds := by
  unfold meir sages at *
  grind

end Talmud.BirdFormula
