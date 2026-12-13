import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 65b:1. Ammi credits her denial of an intervening event against his claim of an event during the ten years.
MODEL: Compare the elapsed ten-year test from marriage with the alleged restart, using common year coordinates. No other conditions modeled.
-/
namespace Talmud.DeniedRestart
open Catalog

def test (v : Person) (creditDenial : Prop) (marriage alleged now : Nat) := v=«rabbi-ammi» ∧ (creditDenial ∧ marriage+10≤now ∨ ¬creditDenial ∧ alleged+10≤now)

theorem criterion (m a n : Nat) :
    test «rabbi-ammi» True m a n ∧ ¬test «rabbi-ammi» False m a n ↔ m+10≤n ∧ n<a+10 := by
  simp [test] at * <;> grind

theorem boundary (m a : Nat) (_h : m<a) :
    test «rabbi-ammi» True m a (m+10) ∧ ¬test «rabbi-ammi» False m a (m+10) := by
  simp [test] at * <;> grind

end Talmud.DeniedRestart
