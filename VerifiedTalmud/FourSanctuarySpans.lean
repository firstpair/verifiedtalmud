import VerifiedTalmud.Catalog

namespace Talmud.FourSanctuarySpans
open Catalog

/- SOURCE: Zevachim 118b:13.
MODELING: Sum the four durations of the baraita without importing absolute dates. Gilgal comprises two successive seven-year spans. -/

def periods (desert : Nat) (gilgal : Nat) (novGibeon : Nat) (shiloh : Nat) (total : Nat) := desert+1=40 ∧ gilgal=7+7 ∧ novGibeon=57 ∧ shiloh+1=370 ∧ total=desert+gilgal+novGibeon+shiloh

theorem totalDuration (desert : Nat) (gilgal : Nat) (novGibeon : Nat) (shiloh : Nat) (total : Nat) : periods desert gilgal novGibeon shiloh total → total=479 := by
  unfold periods at *
  grind

theorem relativeLength (desert : Nat) (gilgal : Nat) (novGibeon : Nat) (shiloh : Nat) (total : Nat) : periods desert gilgal novGibeon shiloh total → shiloh=3*(total-shiloh)+39 := by
  unfold periods at *
  grind

end Talmud.FourSanctuarySpans
