import VerifiedTalmud.Catalog

namespace Talmud.JoinedSegments
open Catalog

/- SOURCE: Rosh Hashanah 26a:16.
MODELING: Model Yosei’s one-shofar reply by counting joined segments as one and separate segments individually. Assume positive segment counts for the comparison. Set aside the naming argument. -/

def one (p : Person) (segments : Nat) (joined : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((joined ∧ 0<segments) ∨ segments=1)

theorem differenceFromCountingParts (segments : Nat) (joined : Prop) : one «rabbi-yose-b-chalafta» segments joined ∧ 1<segments ↔ joined ∧ 1<segments := by
  unfold one at *
  grind

theorem addedSegment (segments : Nat) (joined : Prop) : one «rabbi-yose-b-chalafta» segments joined → (¬one «rabbi-yose-b-chalafta» (segments+1) joined ↔ segments=1 ∧ ¬joined) := by
  unfold one at *
  grind

end Talmud.JoinedSegments
