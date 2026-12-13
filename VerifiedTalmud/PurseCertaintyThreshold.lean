import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 7:4:4. Rabbi Akiva contrasts the second coin with the Sages’ last in a purse with one sacred coin.
MODEL: Index cumulative certainty from one through the size of the purse in the quoted formulation, before later distinctions.
-/
namespace Talmud.PurseCertaintyThreshold
open Catalog

def test (v : Person) (n k : Nat) := v=«rabbi-akiva» ∧ (2≤k ∧ k≤n)

theorem criterion (n k : Nat) (_h : 2≤n) :
    test «rabbi-akiva» n k ∧ k≠n ↔ 2≤k ∧ k<n := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) (h : 2≤n) :
    (∀ k, test «rabbi-akiva» n k → k=n) ↔ n=2 := by
  constructor
  · intro q
    exact (q 2 (by simp [test,h])).symm
  · simp [test] <;> grind

end Talmud.PurseCertaintyThreshold
