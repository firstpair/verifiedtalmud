import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 106a:6-7. Rava locates the disagreement with Rabbi Shimon at charring before ash.
MODEL: Use ordered cutoffs for loss of form and ash. Begin with an otherwise qualifying case and end each rule at its cutoff.
-/
namespace Talmud.CharredInterval
open Catalog

def test (v : Person) (lost ash now : Nat) := v=«shimon-bar-yochai» ∧ lost≤ash ∧ now<lost

theorem criterion (l a n : Nat) (h : l≤a) :
    (n<a ∧ ¬test «shimon-bar-yochai» l a n) ↔ l≤n ∧ n<a := by
  simp [test] at * <;> grind

theorem boundary (l a : Nat) (h : l≤a) :
    (∃ n, n<a ∧ ¬test «shimon-bar-yochai» l a n) ↔ l<a := by
  constructor
  · rintro ⟨n,k⟩
    rw [criterion l a n h] at k
    omega
  · intro x
    exact ⟨l,x,by simp [test]⟩

end Talmud.CharredInterval
