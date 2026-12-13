import VerifiedTalmud.Catalog

namespace Talmud.FiguredMatzah
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:4:11.
MODELING: Test the stated distinction between making a patterned cake and fulfilling the obligation with it. All other requirements are independent. -/

def permission (patterned : Prop) := ¬patterned

def fulfillment (otherwiseFit : Prop) := otherwiseFit

theorem priorRestriction (patterned : Prop) (otherwiseFit : Prop) : fulfillment otherwiseFit ∧ ¬permission patterned ↔ patterned ∧ otherwiseFit := by
  unfold permission fulfillment at *
  grind

theorem neitherDirectionFollows  : permission False ∧ ¬fulfillment False ∧ fulfillment True ∧ ¬permission True := by
  unfold permission fulfillment at *
  grind

end Talmud.FiguredMatzah
