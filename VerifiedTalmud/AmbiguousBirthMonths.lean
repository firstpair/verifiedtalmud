import VerifiedTalmud.Catalog

namespace Talmud.AmbiguousBirthMonths
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:7:1.
MODELING: Use exact month indices for the nine versus seven month alternatives. Compare implied dates, not actual gestation. -/

def firstCase (early : Nat) (birth : Nat) := early+9=birth

def secondCase (late : Nat) (birth : Nat) := late+7=birth

theorem chronologicalOverlap (early : Nat) (late : Nat) (birth : Nat) : firstCase early birth → secondCase late birth → late-early=2 ∧ late<early+3 := by
  unfold firstCase secondCase at *
  grind

theorem separationSuppliedByWaiting (early : Nat) (late : Nat) (birth : Nat) : early+3≤late → firstCase early birth → birth<late+7 ∧ ¬secondCase late birth := by
  unfold firstCase secondCase at *
  grind

end Talmud.AmbiguousBirthMonths
