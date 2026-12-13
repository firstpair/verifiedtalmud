import VerifiedTalmud.Catalog

namespace Talmud.DeferredWarning
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 4:5:1.
MODELING: Separate the immediate ketubah consequence from Yose’s further procedural possibility in the imprisonment case. Assume all additional necessary conditions hold and release occurs at the stated tick. -/

def available (p : Person) (warning : Prop) (release now : Nat) :=
 p=«rabbi-yose-b-chalafta» ∧ warning ∧ release≤now

theorem cross (w : Prop) (r n k : Nat) : ¬available «rabbi-yose-b-chalafta» w r n ∧ available «rabbi-yose-b-chalafta» w r (n+k) ↔ w ∧ n<r ∧ r≤n+k := by
  unfold available at *
  grind

theorem before (r n : Nat) : (∀ w, ¬available «rabbi-yose-b-chalafta» w r n) ↔ n<r := by
  unfold available
  constructor
  · intro h; specialize h True; grind
  · grind

end Talmud.DeferredWarning
