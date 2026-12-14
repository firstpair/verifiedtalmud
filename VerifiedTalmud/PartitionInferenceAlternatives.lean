import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 11b:23-26. Both school rulings allow countermodels separating carrying permissions from domain liability.
MODEL: Use the two suggested pairs of wall thresholds as possibilities alone. Let n count walls in the modeled case.
-/
namespace Talmud.PartitionInferenceAlternatives
open Catalog

def test (s c : Prop) (n : Nat) := (s ∧ (c ∧ 4≤n ∨ ¬c ∧ 3≤n)) ∨ (¬s ∧ (c ∧ 3≤n ∨ ¬c ∧ 2≤n))

theorem criterion (s : Prop) (n : Nat) :
    test s False n ∧ ¬test s True n ↔ (s ∧ n=3 ∨ ¬s ∧ n=2) := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    (test True True n ↔ test False True n) ∧ ¬(test True False n ↔ test False False n) ↔ n=2 := by
  simp [test] at * <;> grind

end Talmud.PartitionInferenceAlternatives
