import VerifiedTalmud.Catalog

namespace Talmud.RedirectedOffering
open Catalog

/- SOURCE: Zevachim 115b:1.
MODELING: Model Rav's reported sufficient conditions for a burnt-offering outcome. Do not treat silence alone as sufficient for every guilt offering. -/

def reported (p : Person) (redirected : Prop) (unspecified : Prop) (valid : Prop) := p=rav ∧ (redirected ∧ unspecified → valid)

def unrestricted (unspecified : Prop) (valid : Prop) := unspecified → valid

theorem needForRedirection (redirected : Prop) (unspecified : Prop) (valid : Prop) : reported rav redirected unspecified valid ∧ ¬unrestricted unspecified valid ↔ ¬redirected ∧ unspecified ∧ ¬valid := by
  unfold reported unrestricted at *
  grind

theorem failureUnderRedirection (redirected : Prop) (unspecified : Prop) (valid : Prop) : reported rav redirected unspecified valid → redirected → ¬valid → ¬unspecified ∧ unrestricted unspecified valid := by
  unfold reported unrestricted at *
  grind

end Talmud.RedirectedOffering
