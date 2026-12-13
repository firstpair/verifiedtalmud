import VerifiedTalmud.Catalog

namespace Talmud.AdditionalCases
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 9:2:3.
MODELING: Jonah’s nonexhaustiveness claim needs one qualifying omission. Test the three offered examples independently as candidate omissions. -/

def additionalCases (p : Person) (remarriage : Prop) (sister : Prop) (brother : Prop) := p=«rabbi-yonah» ∧ (remarriage ∨ sister ∨ brother)

theorem criterion (remarriage : Prop) (sister : Prop) (brother : Prop) : additionalCases «rabbi-yonah» remarriage sister brother ∧ ¬additionalCases «rabbi-yonah» False sister brother ↔ remarriage ∧ ¬sister ∧ ¬brother := by
  unfold additionalCases at *
  grind

theorem consequence (remarriage : Prop) (sister : Prop) (brother : Prop) : (additionalCases «rabbi-yonah» remarriage sister brother ∧ (additionalCases «rabbi-yonah» remarriage sister brother ↔ additionalCases «rabbi-yonah» False sister brother)) ↔ sister ∨ brother := by
  unfold additionalCases at *
  grind

end Talmud.AdditionalCases
