import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 108b:6. Rabbi Shmuel bar Nahmani reports a restriction on the animals taken in sevens.
MODEL: For a single clean kind let n be the candidate count and d those excluded. Model selecting one group of seven without deciding whether more groups are required.
-/
namespace Talmud.ArkAnimalEligibility
open Catalog

def test (v : Person) (n d : Nat) := v=«rabbi-shmuel-b-nahmani» ∧ (d≤n ∧ 7≤n-d)

theorem criterion (n d k : Nat) (h : test «rabbi-shmuel-b-nahmani» n d) :
    test «rabbi-shmuel-b-nahmani» n (d+k) ↔ k≤n-d-7 := by
  simp [test] at * <;> grind

theorem boundary (n d : Nat) (h : d≤n) :
    (¬test «rabbi-shmuel-b-nahmani» n d ∧ test «rabbi-shmuel-b-nahmani» (n+1) d ↔ n=d+6) := by
  simp [test] at * <;> grind

end Talmud.ArkAnimalEligibility
