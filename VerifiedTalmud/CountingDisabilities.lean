import VerifiedTalmud.Catalog

namespace Talmud.CountingDisabilities
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:1:8.
MODELING: Keep the unchanged heads of disability fixed, counting finds and wages either together or separately. -/

def counts (common : Nat) (combined : Nat) (separateCount : Nat) := combined=common+1 ∧ separateCount=common+2

theorem invariantBackground (common : Nat) (combined : Nat) (separateCount : Nat) : counts common combined separateCount → combined=13 → common=12 ∧ separateCount=14 := by
  unfold counts at *
  grind

theorem extensionInvariant (common : Nat) (combined separateCount extra : Nat) : counts common combined separateCount → counts (common+extra) (combined+extra) (separateCount+extra) ∧ separateCount+extra=combined+extra+1 := by
  unfold counts at *
  grind

end Talmud.CountingDisabilities
