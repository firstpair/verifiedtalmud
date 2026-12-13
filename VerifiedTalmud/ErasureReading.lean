import VerifiedTalmud.Catalog

namespace Talmud.ErasureReading
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 10:1:8.
MODELING: Yasa reports the proposed reading of the erased lower condition. A proposed insertion would no longer be the erasure-only explanation. Separate this reading from Rav’s need for confirmation. -/

def reading (p : Person) (upper : Prop) (lowerErased : Prop) (inserted : Prop) := p=«rebbi-yasa-the-fuller-son-in-law-to-rebbi-yose» ∧ upper ∧ lowerErased ∧ ¬inserted

def needs (p : Person) (lowerErased : Prop) (inserted : Prop) := p=rav ∧ (lowerErased ∨ inserted)

theorem concurrentDuties (upper : Prop) (lowerErased : Prop) (inserted : Prop) : reading «rebbi-yasa-the-fuller-son-in-law-to-rebbi-yose» upper lowerErased inserted → needs rav lowerErased inserted := by
  unfold reading needs at *
  grind

theorem unexplainedChange (upper : Prop) (lowerErased : Prop) (inserted : Prop) : upper → (needs rav lowerErased inserted ∧ ¬reading «rebbi-yasa-the-fuller-son-in-law-to-rebbi-yose» upper lowerErased inserted ↔ inserted) := by
  unfold reading needs at *
  grind

end Talmud.ErasureReading
