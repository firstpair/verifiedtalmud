import VerifiedTalmud.Catalog

namespace Talmud.ComparisonDefeater
open Catalog

/- SOURCE: Menachot 6a:5–7.
MODELING: Ashi identifies a disanalogy based on matching restrictions for participants. The reply introduces another case lacking that feature. Test the reach of this objection, not the entire derivation. -/

def comparisonDefeater (p : Person) (initial : Prop) (alternate : Prop) (matched : Prop) := p=«rav-ashi» ∧ (initial ∧ (alternate → matched))

theorem criterion (initial : Prop) (matched : Prop) : comparisonDefeater «rav-ashi» initial True matched ↔ initial ∧ matched := by
  unfold comparisonDefeater at *
  grind

theorem consequence (initial : Prop) (matched : Prop) : comparisonDefeater «rav-ashi» initial False matched ∧ ¬comparisonDefeater «rav-ashi» initial True matched ↔ initial ∧ ¬matched := by
  unfold comparisonDefeater at *
  grind

end Talmud.ComparisonDefeater
