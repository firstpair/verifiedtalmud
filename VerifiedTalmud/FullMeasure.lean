import VerifiedTalmud.Catalog

namespace Talmud.FullMeasure
open Catalog

/- SOURCE: Gittin 70a:6.
MODELING: Pappa reads the universal food expression as including dates despite a favorable description. Compare textual scopes only, not the medical claim. -/

def fullMeasure (p : Person) (full : Prop) (dates : Prop) (exception : Prop) := p=«rav-pappa» ∧ (full ∧ ¬(dates ∧ exception))

theorem criterion (full : Prop) (dates : Prop) : fullMeasure «rav-pappa» full dates False ∧ ¬fullMeasure «rav-pappa» full dates True ↔ full ∧ dates := by
  unfold fullMeasure at *
  grind

theorem consequence (dates : Prop) : ¬fullMeasure «rav-pappa» False dates True ∧ ¬fullMeasure «rav-pappa» False dates False := by
  unfold fullMeasure at *
  grind

end Talmud.FullMeasure
