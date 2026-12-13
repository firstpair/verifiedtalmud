import VerifiedTalmud.Catalog

namespace Talmud.WordCompletion
open Catalog

/- SOURCE: Shabbat 103b:6–8.
MODELING: Use the emended whole-word reading. A positive word length and a longer intended verse are assumed. Track the first complete word only, with no claim about all intermediate marks. -/

def complete (p : Person) (word written : Nat) :=
  p = «shimon-bar-yochai» ∧ word ≤ written

theorem window (w v n : Nat) :
    (complete «shimon-bar-yochai» w n ∧ ¬ v ≤ n) ↔
    w ≤ n ∧ n < v := by
  simp [complete]

theorem distinguishes (w v : Nat) (h : 0 < w) (lt : w < v) :
    ¬ complete «shimon-bar-yochai» w (w-1) ∧
    complete «shimon-bar-yochai» w w ∧ ¬ v ≤ w := by
  simp [complete]
  <;> omega

theorem indistinguishable (w v : Nat) :
    (∀ n, complete «shimon-bar-yochai» w n ↔ v ≤ n) ↔ w = v := by
  simp only [complete, true_and, eq_self]
  constructor
  · intro a
    exact Nat.le_antisymm ((a v).mpr (Nat.le_refl _)) ((a w).mp (Nat.le_refl _))
  · rintro rfl n
    exact Iff.rfl

end Talmud.WordCompletion
