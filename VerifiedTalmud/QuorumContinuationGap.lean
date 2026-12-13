import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 4:4:2. A service begun with ten may finish after some leave but each new service requires a quorum.
MODEL: Count remaining participants and departures, assuming a positive remainder. No further minimum is inferred.
-/
namespace Talmud.QuorumContinuationGap
open Catalog

def test (n d : Nat) := 10≤n ∧ d<n

theorem criterion (n d : Nat) (h : test n d) :
    n-d<10 ↔ n-10<d := by
  simp [test] at * <;> grind

theorem boundary (n d k : Nat) (h : test n d) :
    10≤n-d+k ↔ d+10≤n+k := by
  simp [test] at * <;> grind

end Talmud.QuorumContinuationGap
