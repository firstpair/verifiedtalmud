import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 28b:14. Rabbi Yose HaGelili reasons from mourning for Abijah despite only one good deed.
MODEL: Test a monotone merit-threshold reconstruction of the comparison to Rabbi Yishmael’s sons. This is illustrative, not a general measure of mourning.
-/
namespace Talmud.AbijahMourningInference
open Catalog

def test (v w : Person) (k x : Nat) := v=«rabbi-yose-hagelili» ∧ w=«abijah-the-son-of-jeroboam» ∧ (k≤1 ∧ 1≤x)

theorem criterion (k x : Nat) (q : test «rabbi-yose-hagelili» «abijah-the-son-of-jeroboam» k x) :
    k≤x ∧ x-k=(x-1)+(1-k) := by
  simp [test,«rabbi-yose-hagelili»,«abijah-the-son-of-jeroboam»] at * <;> grind

theorem boundary (k x y : Nat) (q : test «rabbi-yose-hagelili» «abijah-the-son-of-jeroboam» k x) (h : test «rabbi-yose-hagelili» «abijah-the-son-of-jeroboam» k y) :
    test «rabbi-yose-hagelili» «abijah-the-son-of-jeroboam» k (min x y) ∧ k≤min x y := by
  simp [test,«rabbi-yose-hagelili»,«abijah-the-son-of-jeroboam»] at * <;> grind

end Talmud.AbijahMourningInference
