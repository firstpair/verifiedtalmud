import VerifiedTalmud.Catalog

namespace Talmud.TurningInterval
open Catalog

/- SOURCE: Niddah 42a:2–3.
MODELING: Model Rava's contrast between waiting until evening and exclusion throughout the three days. Use abstract elapsed ticks from a common origin and half-open intervals for this impediment alone. -/

def blocked (p : Person) (evening : Nat) (threeDays : Nat) (now : Nat) (turns : Prop) := p=rava ∧ ((turns ∧ now<threeDays) ∨ (¬turns ∧ now<evening))

theorem additionalInterval (evening : Nat) (threeDays : Nat) (now : Nat) : blocked rava evening threeDays now True ∧ ¬blocked rava evening threeDays now False ↔ evening≤now ∧ now<threeDays := by
  unfold blocked at *
  grind

theorem observationInGap (evening : Nat) (threeDays : Nat) (now : Nat) (turns : Prop) : evening≤now → now<threeDays → (blocked rava evening threeDays now turns ↔ turns) := by
  unfold blocked at *
  grind

end Talmud.TurningInterval
