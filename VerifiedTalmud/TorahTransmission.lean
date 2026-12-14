import VerifiedTalmud.Catalog

namespace Talmud.TorahTransmission
open Catalog

/- SOURCE: Berakhot 22a:14.
MODELING: Leave the generation of Yehuda ben Beteira unresolved. Only test the objection that impurity passes to Torah words from the speaker. The block is limited to that ground. -/

def immune (words : Prop) := ¬words

def transfer (speaker : Prop) (words : Prop) := speaker → words

def bar (speaker : Prop) (words : Prop) (blocked : Prop) := blocked ↔ speaker ∧ words

theorem failureOfTransmission (speaker : Prop) (words : Prop) : immune words → speaker → ¬transfer speaker words := by
  unfold immune transfer at *
  grind

theorem independentRestriction (speaker : Prop) (words : Prop) (blocked : Prop) : immune words → blocked → ¬bar speaker words blocked := by
  unfold immune bar at *
  grind

end Talmud.TorahTransmission
