import VerifiedTalmud.Catalog

namespace Talmud.YosefReversesPreference
open Catalog

/- SOURCE: Kiddushin 31a:12.
MODELING: Compare the hypothetical reports Rav Yosef wished to receive before and after hearing the ranking. Hold performance fixed and treat only celebration on the stated ground. -/

def initial (p : Person) (exempt : Prop) (performs : Prop) (celebrate : Prop) := p=«rav-yosef-b-chiyya» ∧ (celebrate ↔ performs ∧ exempt)

def revised (p : Person) (exempt : Prop) (performs : Prop) (celebrate : Prop) := p=«rav-yosef-b-chiyya» ∧ (celebrate ↔ performs ∧ ¬exempt)

theorem reversalUnderPerformance (exempt : Prop) (performs : Prop) (celebrate : Prop) : performs → ¬(initial «rav-yosef-b-chiyya» exempt performs celebrate ↔ revised «rav-yosef-b-chiyya» exempt performs celebrate) := by
  unfold initial revised at *
  grind

theorem commonResponse (exempt : Prop) (performs : Prop) (celebrate : Prop) : initial «rav-yosef-b-chiyya» exempt performs celebrate ∧ revised «rav-yosef-b-chiyya» exempt performs celebrate ↔ ¬performs ∧ ¬celebrate := by
  unfold initial revised at *
  grind

end Talmud.YosefReversesPreference
