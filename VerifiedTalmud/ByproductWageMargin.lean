import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 68b:7-9. Rabbi Shimon requires a full wage and Rabbi Yose son of Rabbi Yehuda accepts even token compensation.
MODEL: Model byproduct value in units where one unit qualifies as the token. Wages are positive and other terms held fixed.
-/
namespace Talmud.ByproductWageMargin
open Catalog

def test (v : Person) (s x : Nat) := 0<s ∧ (v=«shimon-bar-yochai» ∧ s≤x ∨ v=«rabbi-yose-b-yehudah» ∧ 0<x)

theorem criterion (s x : Nat) :
    test «rabbi-yose-b-yehudah» s x ∧ ¬test «shimon-bar-yochai» s x ↔ 0<x ∧ x<s := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (s x k : Nat) (q : test «rabbi-yose-b-yehudah» s x) (h : ¬test «shimon-bar-yochai» s x) :
    (test «shimon-bar-yochai» s (x+k) ↔ s-x≤k) ∧ s-x<s := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.ByproductWageMargin
