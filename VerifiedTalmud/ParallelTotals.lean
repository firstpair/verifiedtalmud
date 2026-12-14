import VerifiedTalmud.Catalog

namespace Talmud.ParallelTotals
open Catalog

/- SOURCE: Tamid 27a:2–4.
MODELING: Compare the two reported aggregate counts. Read two and two additively in the verse, testing a simple hypothesis of overlapping enumeration, without inferring identity from arithmetic. -/

def account (priests : Nat) (levites : Nat) (verses : Nat) := priests=3 ∧ levites=21 ∧ verses=6+4+4+2+2+4+2

theorem totalComparison (priests : Nat) (levites : Nat) (verses : Nat) : account priests levites verses → levites<verses ∧ verses-levites=priests := by
  unfold account at *
  grind

theorem overlapCost (priests : Nat) (levites : Nat) (verses : Nat) (common : Nat) : account priests levites verses → verses+common=priests+levites → common=0 := by
  unfold account at *
  grind

end Talmud.ParallelTotals
