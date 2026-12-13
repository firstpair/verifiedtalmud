import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 3:1:7. Rabbi Shimon ben Yohai’s permitted transit is compared with Rabbi Yose son of Rabbi Yehuda’s exempt-place case.
MODEL: Test the reach of the two precedents, not whether silence about the other case is prohibition.
-/
namespace Talmud.CourtyardTransitExtension
open Catalog

def test (v : Person) (t x : Prop) := t ∧ (v=«shimon-bar-yochai» ∨ v=«rabbi-yose-b-yehudah» ∧ x)

theorem criterion (t x : Prop) :
    test «shimon-bar-yochai» t x ∧ ¬test «rabbi-yose-b-yehudah» t x ↔ t ∧ ¬x := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (t x : Prop) (q : test «rabbi-yose-b-yehudah» t x) :
    test «shimon-bar-yochai» t (¬x) ∧ ¬test «rabbi-yose-b-yehudah» t (¬x) := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.CourtyardTransitExtension
