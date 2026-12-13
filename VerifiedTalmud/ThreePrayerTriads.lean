import VerifiedTalmud.Catalog

namespace Talmud.ThreePrayerTriads
open Catalog

/- SOURCE: Berakhot 55b:8–10.
MODELING: Count the three groups of citations once per verse selected, not by repetitions of key words. Track completed selections up to the prescribed three per group. -/

def progress (changes : Nat) (redemptions : Nat) (peace : Nat) (total : Nat) := changes≤3 ∧ redemptions≤3 ∧ peace≤3 ∧ total=changes+redemptions+peace

theorem completionTest (changes : Nat) (redemptions : Nat) (peace : Nat) (total : Nat) : progress changes redemptions peace total → (total=9 ↔ changes=3 ∧ redemptions=3 ∧ peace=3) := by
  unfold progress at *
  grind

theorem oneMissingVerse (changes : Nat) (redemptions : Nat) (peace : Nat) (total : Nat) : progress changes redemptions peace total → total=8 → (changes=3 ∧ redemptions=3 ∧ peace=2) ∨ (changes=3 ∧ peace=3 ∧ redemptions=2) ∨ (peace=3 ∧ redemptions=3 ∧ changes=2) := by
  unfold progress at *
  grind

end Talmud.ThreePrayerTriads
