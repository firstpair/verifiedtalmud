import VerifiedTalmud.Catalog

namespace Talmud.GarmentBenefit
open Catalog

/- SOURCE: Berakhot 62b:10.
MODELING: Use Yose son of Hanina's homiletic principle for the stated measure of benefit. Separate David's example from a converse generalization. -/

def maxim (p : Person) (contempt : Prop) (warmth : Prop) := p=«rabbi-yose-b-chanina» ∧ (contempt → ¬warmth)

def record (p : Person) (contempt : Prop) (warmth : Prop) := p=«king-david» ∧ contempt ∧ ¬warmth

theorem benefitExcludesTheAntecedent (contempt : Prop) (warmth : Prop) : maxim «rabbi-yose-b-chanina» contempt warmth → warmth → ¬contempt ∧ ¬record «king-david» contempt warmth := by
  unfold maxim record at *
  grind

theorem exampleDoesNotProveConverse (warmth : Prop) : ¬warmth → maxim «rabbi-yose-b-chanina» False warmth ∧ ¬record «king-david» False warmth := by
  unfold maxim record at *
  grind

end Talmud.GarmentBenefit
