import VerifiedTalmud.Catalog

namespace Talmud.SplitProhibitions
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 9:1:13.
MODELING: Compare counting two prohibitions separately under one common textual sanction with counting the shared clause once. Use indicators for applicability. -/

def split (first : Nat) (second : Nat) (count : Nat) := first≤1 ∧ second≤1 ∧ count=first+second

theorem singleClauseGap (first : Nat) (second : Nat) (count : Nat) : split first second count → (1<count ↔ first=1 ∧ second=1) := by
  unfold split at *
  grind

theorem recoverSingleApplication (first : Nat) (second : Nat) (count : Nat) : split first second count → (count=1 ↔ first≠second) := by
  unfold split at *
  grind

end Talmud.SplitProhibitions
