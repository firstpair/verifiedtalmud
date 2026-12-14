import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 95a:10-12. The alternative discussion accepts acquisition by change under Rabbi Meir but questions extension of the penalty.
MODEL: Assume a changed asset and use a supplied nonnegative increment for the separate penalty. The selector includes unintended taking without deciding that issue.
-/
namespace Talmud.ChangePenaltyScope
open Catalog

def test (v : Person) (i u : Prop) (b p x : Nat) := v=«rabbi-meir» ∧ (((i ∨ u) ∧ x=b+p ∨ ¬i ∧ ¬u ∧ x=b))

theorem criterion (i : Prop) (b p x : Nat) :
    test «rabbi-meir» i False b p x ∧ ¬test «rabbi-meir» i True b p x ↔ ¬i ∧ x=b ∧ 0<p := by
  simp [test] at * <;> grind

theorem boundary (i : Prop) (b p x y : Nat) (h : test «rabbi-meir» i False b p x) (k : test «rabbi-meir» i True b p y) :
    x≤y ∧ y-x≤p ∧ (x=y ↔ i ∨ p=0) := by
  simp [test] at * <;> grind

end Talmud.ChangePenaltyScope
