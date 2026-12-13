import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 33b:15-16. Rabbi Shimon assigns burning to nonconsecrated animals slaughtered in the courtyard and includes wild animals.
MODEL: Compare the size of the affected category against the result of covering domestic cases alone. Count animals in two disjoint classes and model the stated disposition only.
-/
namespace Talmud.CourtyardCategoryExtension
open Catalog

def test (v : Person) (d g n : Nat) := v=«shimon-bar-yochai» ∧ (n=d+g)

theorem criterion (d g n : Nat) (q : test «shimon-bar-yochai» d g n) :
    (n=d ↔ g=0) ∧ (n-d=g) := by
  simp [test] at * <;> grind

theorem boundary (d g n k : Nat) (q : test «shimon-bar-yochai» d g n) (h : k≤g) :
    test «shimon-bar-yochai» (d+k) (g-k) n ∧ (n=d+k ↔ k=g) := by
  simp [test] at * <;> grind

end Talmud.CourtyardCategoryExtension
