import VerifiedTalmud.Catalog

namespace Talmud.MaternalCounts
open Catalog

/- SOURCE: Kiddushin 76a:12.
MODELING: Compare the two totals for four mothers in uniform blocks. No identification of the generation of Adda bar Ahava. -/

def counts (root : Nat) (first : Nat) (second : Nat) := root=4 ∧ first=12 ∧ second=16

theorem blockComparison (root : Nat) (first : Nat) (second : Nat) : counts root first second → first=3*root ∧ second=4*root := by
  unfold counts at *
  grind

theorem additionalCoverage (root : Nat) (first : Nat) (second : Nat) : counts root first second → second-first=root ∧ 3*(second-first)=first := by
  unfold counts at *
  grind

end Talmud.MaternalCounts
