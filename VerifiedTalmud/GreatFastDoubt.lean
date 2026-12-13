import VerifiedTalmud.Catalog

namespace Talmud.GreatFastDoubt
open Catalog

/- SOURCE: Jerusalem Talmud Challah 1:1:23.
MODELING: Hisda’s reliance on a timely court as a response to the two-day concern. The sole motive modeled for an extra day is unresolved calendrical uncertainty. -/

def confidence (p : Person) (timely : Prop) (uncertain : Prop) := p=«rav-chisda» ∧ (timely → ¬uncertain)

def precaution (uncertain : Prop) (extra : Prop) := extra → uncertain

theorem noExtraDay (timely : Prop) (uncertain : Prop) (extra : Prop) : confidence «rav-chisda» timely uncertain → timely → precaution uncertain extra → ¬extra := by
  unfold confidence precaution at *
  grind

theorem sourceOfDisagreement (timely : Prop) (uncertain : Prop) (extra : Prop) : confidence «rav-chisda» timely uncertain → precaution uncertain extra → extra → ¬timely := by
  unfold confidence precaution at *
  grind

end Talmud.GreatFastDoubt
