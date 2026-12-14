import VerifiedTalmud.Catalog

namespace Talmud.PairedSeedMeasure
open Catalog

/- SOURCE: Shabbat 90b:1.
MODELING: Split a batch of any one listed seed kind into two portions. Test combined quantity without assuming different species combine. -/

def reaches (first : Nat) (second : Nat) := 2≤first+second

theorem jointThreshold (first : Nat) (second : Nat) : first<2 → second<2 → (reaches first second ↔ first=1 ∧ second=1) := by
  unfold reaches at *
  grind

theorem minimumAddedPortion (first : Nat) (second : Nat) : reaches first second ↔ 2-first≤second := by
  unfold reaches at *
  grind

end Talmud.PairedSeedMeasure
