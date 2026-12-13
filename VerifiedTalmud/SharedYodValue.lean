import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 2:6:8. The first interpretation divides the removed yod equally between Sarah and Abraham.
MODEL: Use the conventional letter value ten and two nonnegative integer shares. Keep this arithmetic reading separate from the later placement of the letter in Joshua’s name.
-/
namespace Talmud.SharedYodValue
open Catalog

def test (v w : Person) (s a : Nat) := v=«sarah» ∧ w=«abraham» ∧ (s+a=10 ∧ s=a)

theorem criterion (s a : Nat) :
    test «sarah» «abraham» s a ↔ s=5 ∧ a=5 := by
  simp [test,«sarah»,«abraham»] at * <;> grind

theorem boundary (s a : Nat) (q : test «sarah» «abraham» s a) (k : Nat) (h : k≤a) :
    (s+k)+(a-k)=10 ∧ (test «sarah» «abraham» (s+k) (a-k) ↔ k=0) := by
  simp [test,«sarah»,«abraham»] at * <;> grind

end Talmud.SharedYodValue
