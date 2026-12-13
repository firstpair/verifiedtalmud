import VerifiedTalmud.Catalog

namespace Talmud.RoyalAndPersonalDelay
open Catalog

/- SOURCE: Sotah 9a:10–12.
MODELING: Compare the king's dismissal condition with the personal full-measure condition. Where both are applied, assume both times exist and neither condition is sufficient. Preserve the alternative attachment in the intervening paragraph. -/

def royal (judgment : Nat) (dismissal : Nat) := dismissal≤judgment

def personal (judgment : Nat) (fullMeasure : Nat) := fullMeasure≤judgment

theorem earliestJointTime (judgment : Nat) (dismissal : Nat) (fullMeasure : Nat) : royal judgment dismissal ∧ personal judgment fullMeasure ↔ max dismissal fullMeasure≤judgment := by
  unfold royal personal
  omega

theorem divergence (judgment : Nat) (dismissal : Nat) (fullMeasure : Nat) : royal judgment dismissal → ¬personal judgment fullMeasure → dismissal<fullMeasure ∧ judgment-dismissal<fullMeasure-dismissal := by
  unfold royal personal at *
  grind

end Talmud.RoyalAndPersonalDelay
