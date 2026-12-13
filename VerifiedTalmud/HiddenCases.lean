import VerifiedTalmud.Catalog

namespace Talmud.HiddenCases
open Catalog

/- SOURCE: Sotah 45a:11–12.
MODELING: Rav explains the different contextual treatment of hidden items. Track inclusion for this feature alone under the two readings. -/

def contextual (p : Person) (hidden : Prop) (found : Prop) (sheaf : Prop) := p=rav ∧ (found ↔ ¬hidden) ∧ sheaf

theorem diagnosticExclusion (hidden : Prop) (found : Prop) (sheaf : Prop) : contextual rav hidden found sheaf → (¬found ∧ sheaf ↔ hidden) := by
  unfold contextual at *
  grind

theorem agreementOnExposure (hidden : Prop) (found : Prop) (sheaf : Prop) : contextual rav hidden found sheaf → ((found ↔ sheaf) ↔ ¬hidden) := by
  unfold contextual at *
  grind

end Talmud.HiddenCases
