import VerifiedTalmud.Catalog

namespace Talmud.ThreeComparisons
open Catalog

/- SOURCE: Bekhorot 33a:4–5.
MODELING: Test Akiva’s additional use of the comparison against the three competing textual assignments. Assume a new use requires its own occurrence unless uses overlap. Shared counts saved occurrences. -/

def capacity (p : Person) (other : Nat) (shared : Nat) (needs : Nat) := p=Person.akiva ∧ needs=other+1 ∧ needs≤3+shared

theorem exhaustedText (other : Nat) (shared : Nat) (needs : Nat) : other=3 → capacity Person.akiva other shared needs → shared≥1 ∧ needs=4 := by
  unfold capacity at *
  grind

theorem noOverlap (other : Nat) (shared : Nat) (needs : Nat) : shared=0 → capacity Person.akiva other shared needs → other≤2 := by
  unfold capacity at *
  grind

end Talmud.ThreeComparisons
