import VerifiedTalmud.Catalog

namespace Talmud.PurposeAttribution
open Catalog

/- SOURCE: Shabbat 107b:9.
MODELING: Use Rav’s attribution to Simeon for the contrast of purposes. Treat creating an opening and relief alone as mutually exclusive alternatives. -/

def caseRule (p : Person) (intended : Prop) (relief : Prop) (liable : Prop) := p=«shimon-bar-yochai» ∧ (intended → liable) ∧ (relief → ¬liable)

theorem purposeInferred (intended : Prop) (relief : Prop) (liable : Prop) : caseRule «shimon-bar-yochai» intended relief liable → intended ∨ relief → (liable ↔ intended) ∧ (¬liable ↔ relief) := by
  unfold caseRule at *
  grind

theorem scopeRestriction (intended : Prop) (relief : Prop) (liable : Prop) : intended → relief → ¬caseRule «shimon-bar-yochai» intended relief liable := by
  unfold caseRule at *
  grind

end Talmud.PurposeAttribution
