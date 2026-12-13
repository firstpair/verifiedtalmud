import VerifiedTalmud.Catalog

namespace Talmud.ProcessedResale
open Catalog

/- SOURCE: Avodah Zarah 65b:7–10.
MODELING: Compare Rava’s first permission to resell the wheat with his narrower revised permission. Bread means ground and baked, absent means no Jewish observer. -/

def processedResale (p : Person) (buyer : Prop) (bread : Prop) (absent : Prop) := p=rava ∧ (buyer ∧ bread ∧ absent)

theorem criterion (buyer : Prop) (bread : Prop) (absent : Prop) : buyer ∧ ¬processedResale rava buyer bread absent ↔ buyer ∧ (¬bread ∨ ¬absent) := by
  unfold processedResale at *
  grind

theorem consequence (buyer : Prop) (bread : Prop) : processedResale rava buyer bread True ∧ ¬processedResale rava buyer bread False ↔ buyer ∧ bread := by
  unfold processedResale at *
  grind

end Talmud.ProcessedResale
