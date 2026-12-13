import VerifiedTalmud.Catalog

namespace Talmud.TwoThresholds
open Catalog

/- SOURCE: Pesachim 85a:8–10.
MODELING: Do not assign the two quantities to Huna and Ḥisda individually. Compare the two anonymous measures in the continuation. Assume only common units. -/

def twoThresholds (quantity : Nat) (olive : Nat) (egg : Nat) := olive≤quantity ∧ quantity<egg

theorem criterion (quantity : Nat) (olive : Nat) (egg : Nat) (h : twoThresholds quantity olive egg) : olive<egg := by
  unfold twoThresholds at *
  grind

theorem consequence (olive : Nat) (egg : Nat) : twoThresholds olive olive egg ↔ olive<egg := by
  unfold twoThresholds at *
  grind

/- SOURCE: Pesachim 85a:8–9.
MODELING: Huna and Ḥisda supply distinct reasons without a fixed attribution. Suspicion corresponds to improper intent and negligence to leftovers. Track which topic belongs to Huna, not who held which threshold. -/

def unassignedTopic (p : Person) (suspicion : Prop) (improper : Prop) (leftovers : Prop) := p=«rav-huna» ∧ ((suspicion ↔ improper) ∧ (leftovers ↔ ¬improper))

theorem unassignedTopicCase (suspicion : Prop) (improper : Prop) : unassignedTopic «rav-huna» suspicion improper True ↔ ¬suspicion ∧ ¬improper := by
  unfold unassignedTopic at *
  grind

theorem unassignedTopicResult : unassignedTopic «rav-huna» True True False ∧ unassignedTopic «rav-huna» False False True := by
  unfold unassignedTopic at *
  grind

end Talmud.TwoThresholds
