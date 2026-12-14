import VerifiedTalmud.Catalog

namespace Talmud.SuspicionAndSource
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:6:7.
MODELING: Reconstruct the wife's challenge as an inference about observance. Use the husband's distinction between scriptural and rabbinic grounds as his answer, without endorsing it. -/

def general (suspect : Prop) (separates : Prop) := suspect → ¬separates

def qualified (suspect : Prop) (separates : Prop) (sameLevel : Prop) := sameLevel → suspect → ¬separates

theorem patternRequiringDistinction (suspect : Prop) (separates : Prop) (sameLevel : Prop) : qualified suspect separates sameLevel ∧ ¬general suspect separates ↔ suspect ∧ separates ∧ ¬sameLevel := by
  unfold general qualified at *
  grind

theorem limitsOfTheReply (suspect : Prop) (sameLevel : Prop) : ¬sameLevel → ∀ b : Prop, qualified suspect b sameLevel := by
  unfold qualified at *
  grind

end Talmud.SuspicionAndSource
