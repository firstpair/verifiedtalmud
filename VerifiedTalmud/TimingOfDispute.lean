import VerifiedTalmud.Catalog

namespace Talmud.TimingOfDispute
open Catalog

/- SOURCE: Temurah 20b:14–15.
MODELING: Use Nahman's corrected report of agreement after atonement. Treat the preceding dispute as unresolved for a particular verdict and preserve the ensuing objection. -/

def version (p : Person) (prior : Prop) (accepted : Prop) (disagree : Prop) := p=«rav-nachman-b-yaakov» ∧ (prior ↔ disagree) ∧ (¬prior → accepted)

theorem rejectedOutcome (prior : Prop) (accepted : Prop) (disagree : Prop) : version «rav-nachman-b-yaakov» prior accepted disagree → ¬accepted → prior ∧ disagree := by
  unfold version at *
  grind

theorem ambiguousPositiveAnswer (prior : Prop) (disagree : Prop) : version «rav-nachman-b-yaakov» prior True disagree ↔ (prior ↔ disagree) := by
  unfold version at *
  grind

end Talmud.TimingOfDispute
