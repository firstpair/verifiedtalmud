import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 5a:20. Shimon ben Yoḥai predicates the same necessary condition of Torah, the land and the world to come.
MODEL: Represent the condition in each case by a shared predicate. This is a reading of the homily without any claim of sufficiency.
-/
namespace Talmud.ThreeGiftsCondition
open Catalog

def test (v : Person) (torah land world condition : Prop) := v=«shimon-bar-yochai» ∧ (torah → condition) ∧ (land → condition) ∧ (world → condition)

theorem criterion (t l w c : Prop) :
    test «shimon-bar-yochai» t l w c ↔ ((t ∨ l ∨ w) → c) := by
  simp [test] at * <;> grind

theorem boundary (t l w c : Prop) :
    test «shimon-bar-yochai» t l False c ∧ ¬test «shimon-bar-yochai» t l w c ↔ ¬t ∧ ¬l ∧ w ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.ThreeGiftsCondition
