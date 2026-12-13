import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 3:7:5-6. Hefa tests Abime with ascending and descending sets of five loaves.
MODEL: Count completed nested sets only, not liability. Follow Hebrew first loaf versus all five despite the English reversal in the latter case and the ambiguity of oath polarity.
-/
namespace Talmud.NestedLoafThresholds
open Catalog

def test (v w : Person) (k n : Nat) := v=«hefa-brother-of-abime» ∧ w=«abime-the-brother-of-hefa» ∧ (1≤k ∧ k≤5 ∧ k≤n)

theorem criterion (k : Nat) :
    test «hefa-brother-of-abime» «abime-the-brother-of-hefa» k 5 ∧ ¬test «hefa-brother-of-abime» «abime-the-brother-of-hefa» k 1 ↔ 2≤k ∧ k≤5 := by
  simp [test,«hefa-brother-of-abime»,«abime-the-brother-of-hefa»] at * <;> grind

theorem boundary (k n : Nat) (q : k≤5) :
    test «hefa-brother-of-abime» «abime-the-brother-of-hefa» k (n+1) ∧ ¬test «hefa-brother-of-abime» «abime-the-brother-of-hefa» k n ↔ k=n+1 := by
  simp [test,«hefa-brother-of-abime»,«abime-the-brother-of-hefa»] at * <;> grind

end Talmud.NestedLoafThresholds
