import VerifiedTalmud.Catalog

namespace Talmud.TwoTribunals
open Catalog

/- SOURCE: Shevuot 21a:6–7.
MODELING: Compare Rav Pappa's proposed general reading of nonabsolution with Abaye's restriction to the named divine subject. Heavenly and earthly denote availability of clearance in the respective forums. -/

def blanket (p : Person) (heavenly : Prop) (earthly : Prop) := p=«rav-pappa» ∧ ¬heavenly ∧ ¬earthly

def specific (p : Person) (heavenly : Prop) (earthly : Prop) := p=abaye ∧ ¬heavenly ∧ earthly

theorem sharedConsequence (heavenly : Prop) (earthly : Prop) : blanket «rav-pappa» heavenly earthly ∨ specific abaye heavenly earthly ↔ ¬heavenly := by
  unfold blanket specific at *
  grind

theorem discriminatingEvidence (heavenly : Prop) (earthly : Prop) : blanket «rav-pappa» heavenly earthly ∨ specific abaye heavenly earthly → (specific abaye heavenly earthly ↔ earthly) ∧ (blanket «rav-pappa» heavenly earthly ↔ ¬earthly) := by
  unfold blanket specific at *
  grind

end Talmud.TwoTribunals
