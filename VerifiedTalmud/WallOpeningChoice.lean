import VerifiedTalmud.Catalog

namespace Talmud.WallOpeningChoice
open Catalog

/- SOURCE: Eruvin 76b:14.
MODELING: Restrict to the Mishnah's qualifying breaches in whole cubits. The one-eruv option survives in both cases. Track availability of separate ones. -/

def separate (width : Nat) := width≤10

theorem lostOption (width : Nat) (more : Nat) : separate width → (¬separate (width+more) ↔ 10-width<more) := by
  unfold separate at *
  grind

theorem sharpBoundary (width : Nat) : separate width ∧ ¬separate (width+1) ↔ width=10 := by
  unfold separate at *
  grind

end Talmud.WallOpeningChoice
