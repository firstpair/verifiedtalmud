import VerifiedTalmud.Catalog

namespace Talmud.ClaimantCredibility
open Catalog

/- SOURCE: Kiddushin 63b:4–6.
MODELING: Restrict to a sole claimant. The father-report case is compared for divorce and marriage, and the self-report concession is tested for marriage only. No extension to multiple claimants. -/

def ravRule (p : Person) (fatherReport : Prop) (marriage : Prop) := p=rav ∧ fatherReport ∧ ¬marriage

def asiRule (p : Person) (fatherReport : Prop) := p=«rav-assi» ∧ fatherReport

theorem scopeOfDispute (fatherReport : Prop) (marriage : Prop) : asiRule «rav-assi» fatherReport ∧ ¬ravRule rav fatherReport marriage ↔ fatherReport ∧ marriage := by
  unfold ravRule asiRule at *
  grind

theorem differentSource  : asiRule «rav-assi» True ∧ ¬asiRule «rav-assi» False ∧ ravRule rav True False ∧ ¬ravRule rav True True := by
  unfold ravRule asiRule at *
  grind

end Talmud.ClaimantCredibility
