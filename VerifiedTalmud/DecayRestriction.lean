import VerifiedTalmud.Catalog

namespace Talmud.DecayRestriction
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 4:1:4.
MODELING: Yose bar Hanina qualifies the stated materials. Decayed denotes substantial decomposition only. -/

def qualified (p : Person) (material : Prop) (decayed : Prop) := p=«rabbi-yose-b-chanina» ∧ material ∧ ¬decayed

theorem difference (material : Prop) (decayed : Prop) : material ∧ ¬qualified «rabbi-yose-b-chanina» material decayed ↔ material ∧ decayed := by
  unfold qualified at *
  grind

theorem noImprovement (material : Prop) : ¬qualified «rabbi-yose-b-chanina» material True ∧ (qualified «rabbi-yose-b-chanina» material False ↔ material) := by
  unfold qualified at *
  grind

end Talmud.DecayRestriction
