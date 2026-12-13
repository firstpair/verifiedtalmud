import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 2b:9-11. The barrel challenge to Shammai separates the first three days of certainty from later doubt.
MODEL: Use positive ordinal days after inspection under the parenthetical initial-days reading. Count the part of an otherwise continuous run that falls into the doubtful period, without settling the competing presumptions.
-/
namespace Talmud.BarrelThreeDayChallenge
open Catalog

def test (v : Person) (n d : Nat) := v=«shammai» ∧ (d=n-3)

theorem criterion (n d : Nat) (h : test «shammai» n d) :
    n=d+min n 3 ∧ (d>0 ↔ n>3) := by
  simp [test] at * <;> omega

theorem boundary (n d k t : Nat) (h : test «shammai» n d) (q : test «shammai» (n+k) t) :
    t-d=k-min k (3-n) := by
  simp [test] at * <;> omega

end Talmud.BarrelThreeDayChallenge
