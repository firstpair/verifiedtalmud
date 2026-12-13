import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 60a:9. Rabbah bar Avuha’s separate neighborhood eruvin provide reciprocal remainders despite inability to combine.
MODEL: Assume at least one neighborhood and split into a positive chosen group and its outside witnesses.
-/
namespace Talmud.MahozanNeighborhoodWitness
open Catalog

def test (v : Person) (n k : Nat) := v=«rabbah-b-avuha» ∧ (0<k ∧ k<n)

theorem criterion (n k : Nat) :
    test «rabbah-b-avuha» n k ↔ test «rabbah-b-avuha» n (n-k) := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (h : test «rabbah-b-avuha» n k) :
    ¬test «rabbah-b-avuha» n (k+1) ↔ n=k+1 := by
  simp [test] at * <;> grind

end Talmud.MahozanNeighborhoodWitness
