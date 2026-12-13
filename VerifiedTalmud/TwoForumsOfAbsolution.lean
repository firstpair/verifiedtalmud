import VerifiedTalmud.Catalog

namespace Talmud.TwoForumsOfAbsolution
open Catalog

/- SOURCE: Temurah 3b:1–2.
MODELING: Compare Rav Pappa's proposed total denial with Abaye's restriction to the heavenly forum. Earthly represents the possibility under the specified conditions. -/

def absolute (p : Person) (heavenly : Prop) (earthly : Prop) := p=«rav-pappa» ∧ ¬heavenly ∧ ¬earthly

def restricted (p : Person) (heavenly : Prop) (earthly : Prop) := p=abaye ∧ ¬heavenly ∧ earthly

theorem sharedNegative (heavenly : Prop) (earthly : Prop) : absolute «rav-pappa» heavenly earthly ∨ restricted abaye heavenly earthly ↔ ¬heavenly := by
  unfold absolute restricted at *
  grind

theorem noCollapse (heavenly : Prop) (earthly : Prop) : (absolute «rav-pappa» heavenly earthly ∨ restricted abaye heavenly earthly) → ((heavenly ↔ earthly) ↔ absolute «rav-pappa» heavenly earthly) := by
  unfold absolute restricted at *
  grind

end Talmud.TwoForumsOfAbsolution
