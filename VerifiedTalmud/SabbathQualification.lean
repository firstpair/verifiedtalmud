import VerifiedTalmud.Catalog

namespace Talmud.SabbathQualification
open Catalog

/- SOURCE: Yoma 85b:2.
MODELING: Yose son of Judah’s restrictive particle allows exceptions. Test the gap between locating an exception and identifying the particular life case, with all other exceptions pooled. -/

def limit (p : Person) (life : Prop) (other : Prop) := p=«rabbi-yose-b-yehudah» ∧ (life ∨ other)

theorem specificGap (life : Prop) (other : Prop) : limit «rabbi-yose-b-yehudah» life other → (¬life → other) := by
  unfold limit at *
  grind

theorem identification (life : Prop) (other : Prop) : (limit «rabbi-yose-b-yehudah» life other ↔ life) ↔ (other → life) := by
  unfold limit at *
  grind

end Talmud.SabbathQualification
