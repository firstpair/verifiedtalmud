import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:2:9. Rabbi Shimon ben Yoḥai revises his wish for a second mouth after considering slander from one.
MODEL: Express the a fortiori premise as nondecreasing burden against fixed capacity, without quantifying actual human conduct.
-/
namespace Talmud.TwoMouthObjection
open Catalog

def test (v : Person) (a b c : Nat) := v=«shimon-bar-yochai» ∧ (a≤b ∧ c<a)

theorem criterion (a b c : Nat) (h : test «shimon-bar-yochai» a b c) :
    c<b ∧ b-c=(a-c)+(b-a) := by
  simp [test] at * <;> grind

theorem boundary (a b c k : Nat) (h : test «shimon-bar-yochai» a b c) :
    b≤c+k ↔ (a-c)+(b-a)≤k := by
  simp [test] at * <;> grind

end Talmud.TwoMouthObjection
