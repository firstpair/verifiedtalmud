import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 46b:10-11. Rabbi Yose treats absence of express aims as compatible with validity under the court’s stipulation.
MODEL: Let k be the number of expressed general aims, and d a disqualifying thought by the officiant. Encode validity by one and invalidity by zero. In otherwise valid cases test the two endpoints of all six aims versus silence. The court’s rule disregards a bystander’s intention. Partial articulation is left open.
-/
namespace Talmud.IntentionAllocation
open Catalog

def test (v : Person) (d : Prop) (k n : Nat) := v=«rabbi-yose-b-chalafta» ∧ ((k=0 ∨ k=6) ∧ (n=0 ↔ d) ∧ n≤1)

theorem criterion (d : Prop) (k n : Nat) (q : test «rabbi-yose-b-chalafta» d k n) :
    test «rabbi-yose-b-chalafta» d 0 n ∧ test «rabbi-yose-b-chalafta» d 6 n ∧ (n=1 ↔ ¬d) := by
  simp [test] at * <;> grind

theorem boundary (d e : Prop) (k n m : Nat) (q : test «rabbi-yose-b-chalafta» d k n) (h : test «rabbi-yose-b-chalafta» e 0 m) :
    (n≠m ↔ ¬(d ↔ e)) := by
  simp [test] at * <;> grind

end Talmud.IntentionAllocation
