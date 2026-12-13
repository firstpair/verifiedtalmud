import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 5b:22. Rabbi Shimon extends the requirement concerning the whole group of witnesses beyond two.
MODEL: Count members found conspirators within a group of at least two, with all other prerequisites fixed. Consider the collective threshold alone.
-/
namespace Talmud.WitnessCollectiveThreshold
open Catalog

def test (v : Person) (n x : Nat) := v=«shimon-bar-yochai» ∧ (2≤n ∧ x≤n ∧ n≤x)

theorem criterion (n x m y : Nat) (q : x≤n) (h : y≤m) (i : 2≤n) (j : 2≤m) :
    test «shimon-bar-yochai» (n+m) (x+y) ↔ test «shimon-bar-yochai» n x ∧ test «shimon-bar-yochai» m y := by
  simp [test] at * <;> grind

theorem boundary (n x : Nat) (h : x≤n) (i : 2≤n) :
    ¬test «shimon-bar-yochai» n x ∧ test «shimon-bar-yochai» n (x+1) ↔ n-x=1 := by
  simp [test] at * <;> grind

end Talmud.WitnessCollectiveThreshold
