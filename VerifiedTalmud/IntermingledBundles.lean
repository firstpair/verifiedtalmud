import VerifiedTalmud.Catalog
/-! 72b:1. One prohibited bundle. Measure total permitted bundles against the sages’ threshold, keeping Rabbi Meir’s dissent distinct. -/
namespace Talmud.IntermingledBundles
open Catalog

def nullified (view : Option Person) (permitted : Nat) :=
  view ≠ some «rabbi-meir» ∧ view = none ∧ 201 ≤ permitted + 1


theorem boundary (n : Nat) :
    (nullified none n ∧ ¬nullified (some «rabbi-meir») n) ↔ 200 ≤ n := by simp [nullified] <;> omega

theorem addition (n k : Nat) :
    (nullified none (n+k) ∧ ¬nullified (some «rabbi-meir») (n+k)) ↔ 200 - n ≤ k := by simp [nullified] <;> omega

end Talmud.IntermingledBundles
