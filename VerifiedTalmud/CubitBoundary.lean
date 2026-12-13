import VerifiedTalmud.Catalog

namespace Talmud.CubitBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 10:5:1.
MODELING: Compare two distinct distance clauses on one integral scale. The ordinary clause speaks of moving an object beyond four cubits. Judah’s additional clause speaks of walking four before spitting. -/

def crosses (caseId : Option Person) (n : Nat) :=
  if caseId=some «rabbi-yehudah-b-ilai» then 4≤n else 4<n

theorem difference (n : Nat) : (crosses (some «rabbi-yehudah-b-ilai») n ∧ ¬crosses none n) ↔ n=4 := by
  simp [crosses] <;> omega

theorem combined (a b : Nat) (h : ¬crosses (some «rabbi-yehudah-b-ilai») a) (k : ¬crosses (some «rabbi-yehudah-b-ilai») b) : crosses (some «rabbi-yehudah-b-ilai») (a+b) ↔ 4-a≤b ∧ 0<a := by
  simp [crosses] at *; omega

end Talmud.CubitBoundary
