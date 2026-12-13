import VerifiedTalmud.Catalog

namespace Talmud.RecantedCession
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:2:5.
MODELING: Second account only. Test persistence of a cession after attempted withdrawal, allowing prior appropriation to protect the recipients. -/

def meir (p : Person) (ceded : Prop) (retracted : Prop) (secured : Prop) := p=«rabbi-meir» ∧ ceded ∧ (secured ∨ ¬retracted)

def rabbis (ceded : Prop) := ceded

theorem whereSpeedMatters (ceded : Prop) (retracted : Prop) (secured : Prop) : rabbis ceded ∧ ¬meir «rabbi-meir» ceded retracted secured ↔ ceded ∧ retracted ∧ ¬secured := by
  unfold meir rabbis at *
  grind

theorem earlyProtection (ceded : Prop) (retracted : Prop) (secured : Prop) : secured → (meir «rabbi-meir» ceded retracted secured ↔ rabbis ceded) := by
  unfold meir rabbis at *
  grind

end Talmud.RecantedCession
