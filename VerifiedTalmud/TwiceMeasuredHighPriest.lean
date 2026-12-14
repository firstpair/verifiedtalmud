import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 87b:22. Rabbi Shimon assigns the extra measure of a log and a half to morning and evening portions.
MODEL: Count in half-logs. Distinguish an exact daily sum from a correct split.
-/
namespace Talmud.TwiceMeasuredHighPriest
open Catalog

def test (v : Person) (m e : Nat) := v=«shimon-bar-yochai» ∧ (m=3 ∧ e=3)

theorem criterion (m e : Nat) (h : m+e=6) :
    test «shimon-bar-yochai» m e ↔ m=e := by
  simp [test] at * <;> grind

theorem boundary (m e d : Nat) (h : m+e=6) (k : m≤e) :
    test «shimon-bar-yochai» (m+d) (e-d) ↔ 2*d=e-m := by
  simp [test] at * <;> grind

end Talmud.TwiceMeasuredHighPriest
