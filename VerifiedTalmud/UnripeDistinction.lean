import VerifiedTalmud.Catalog

namespace Talmud.UnripeDistinction
open Catalog

/- SOURCE: Sukkah 36a:8–9.
MODELING: Abaye proposes beauty as an independent condition. Test the inference to lack of fruit status under the two-condition hypothesis, without deciding tithes. -/

def fails (p : Person) (fruit : Prop) (beauty : Prop) := p=abaye ∧ (¬(fruit ∧ beauty))

theorem criterion (fruit : Prop) (beauty : Prop) : fails abaye fruit beauty ∧ fruit ↔ fruit ∧ ¬beauty := by
  unfold fails at *
  grind

theorem consequence (beauty : Prop) : (fails abaye True beauty ↔ fails abaye False beauty) ↔ ¬beauty := by
  unfold fails at *
  grind

end Talmud.UnripeDistinction
