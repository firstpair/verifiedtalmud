import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 2:2:1. Rabbi Shimon counters the Sages’ severity inference by comparing other allowances.
MODEL: Test whether a proposed global transfer of leniencies can coexist with an exception for another product.
-/
namespace Talmud.OilInferenceObjection
open Catalog

def test (v : Person) (t x a b : Prop) := v=«shimon-bar-yochai» ∧ ((t → x) ∧ (a → b))

theorem criterion (t x a b : Prop) (h : test «shimon-bar-yochai» t x a b) (q : t ∧ a) :
    x ∧ b := by
  simp [test] at * <;> grind

theorem boundary (t x : Prop) :
    ¬test «shimon-bar-yochai» t x True False ∧ (test «shimon-bar-yochai» t x False False ↔ (t → x)) := by
  simp [test] at * <;> grind

end Talmud.OilInferenceObjection
