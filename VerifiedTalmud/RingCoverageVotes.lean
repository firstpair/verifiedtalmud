import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 18a:11-13. Rabbi Yose son of Rabbi Yehuda requires a majority where the first opinion requires entirety.
MODEL: Use equal units of the complete ring, restricting to the uncontested subject of the report.
-/
namespace Talmud.RingCoverageVotes
open Catalog

def test (v : Person) (covered omitted : Nat) := v=«rabbi-yose-b-yehudah» ∧ covered>omitted

theorem criterion (c m : Nat) :
    test «rabbi-yose-b-yehudah» c m ∧ m≠0 ↔ 1≤m ∧ m+1≤c := by
  simp [test] at * <;> grind

theorem boundary (c m k : Nat)  :
    ¬test «rabbi-yose-b-yehudah» (c-k) (m+k) ↔ c≤m+2*k := by
  simp [test] at * <;> grind

end Talmud.RingCoverageVotes
