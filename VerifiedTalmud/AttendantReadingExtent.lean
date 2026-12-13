import VerifiedTalmud.Catalog

namespace Talmud.AttendantReadingExtent
open Catalog

/- SOURCE: Shabbat 12b:8.
MODELING: Model the distinction between arranging section openings and reading whole sections. Count separately the opening units and nonopening units and test the quantitative limit only. -/

def within (heads : Nat) (readCount : Nat) := readCount≤heads

def complete (heads : Nat) (body : Nat) (readCount : Nat) := readCount=heads+body

theorem nonemptyRemainder (heads : Nat) (body : Nat) (readCount : Nat) : complete heads body readCount → (within heads readCount ↔ body=0) := by
  unfold within complete at *
  grind

theorem maximumExtension (heads : Nat) (body : Nat) (readCount : Nat) : within heads readCount → ∀ n, complete heads body (readCount+n) → n=body+(heads-readCount) := by
  unfold within complete at *
  grind

end Talmud.AttendantReadingExtent
