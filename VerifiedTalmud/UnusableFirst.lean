import VerifiedTalmud.Catalog

namespace Talmud.UnusableFirst
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:9.
MODELING: Zeira’s reported sufficient condition for immediate disposition contrasts with Yose’s deferred treatment. Read Hebrew damim as monetary value, English has blood. -/

def ground (p : Person) (usable : Prop) (valueUsable : Prop) (immediate : Prop) := p=«rav-zera» ∧ (¬usable ∧ ¬valueUsable → immediate)

def deferral (immediate : Prop) := ¬immediate

theorem compatibility (usable : Prop) (valueUsable : Prop) (immediate : Prop) : ground «rav-zera» usable valueUsable immediate → deferral immediate → usable ∨ valueUsable := by
  unfold ground deferral at *
  grind

theorem noConverse  : ground «rav-zera» False True True ∧ ground «rav-zera» False True False := by
  unfold ground at *
  grind

end Talmud.UnusableFirst
