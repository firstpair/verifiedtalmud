import VerifiedTalmud.Catalog

namespace Talmud.IncidentalHoliday
open Catalog

/- SOURCE: Shabbat 24a:6.
MODELING: Use Rav’s haftara example as cited by Abaye. Mention denotes an obligation in this blessing. The reading here exists by virtue of Sabbath. -/

def caseRule (p : Person) (sabbath : Prop) (moon : Prop) (reading : Prop) (mention : Prop) := p=rav ∧ (reading ↔ sabbath) ∧ (sabbath ∧ moon → ¬mention)

theorem occasionTest (sabbath : Prop) (moon : Prop) (reading : Prop) (mention : Prop) : caseRule rav sabbath moon reading mention → reading → moon → ¬mention := by
  unfold caseRule at *
  grind

theorem counterfactualLimit (sabbath : Prop) (moon : Prop) (reading : Prop) (mention : Prop) : caseRule rav sabbath moon reading mention → mention → reading → ¬moon := by
  unfold caseRule at *
  grind

end Talmud.IncidentalHoliday
