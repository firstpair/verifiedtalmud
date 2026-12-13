import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 74b:2-4. Rabbi Shimon ben Yoḥai’s younger convert case defeats the proposed converse linking two marriage permissions.
MODEL: Represent the younger cases admitted under both tests and other cases admitted only by the second. Restrict to the proposed reading.
-/
namespace Talmud.LineageConverse
open Catalog

def test (v : Person) (younger older first second : Nat) := v=«shimon-bar-yochai» ∧ first=younger ∧ second=younger+older

theorem criterion (y o a b : Nat) (h : test «shimon-bar-yochai» y o a b) :
    a+b>y+o ↔ y>0 := by
  simp [test] at * <;> grind

theorem boundary (y o a b : Nat) (h : test «shimon-bar-yochai» y o a b) :
    b-a=o ∧ (a=b ↔ o=0) := by
  simp [test] at * <;> grind

end Talmud.LineageConverse
