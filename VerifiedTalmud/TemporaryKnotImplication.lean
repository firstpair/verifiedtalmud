import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 15:2:1. Rabbi Yehuda exempts impermanent knots and permits the rope in the bucket case.
MODEL: Distinguish permission p from absence of liability. Let b select the cited rope case, k permanence and l liability. Permission rules out liability. The one-way exemption is not made a sufficient permission.
-/
namespace Talmud.TemporaryKnotImplication
open Catalog

def test (v : Person) (b k l p : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((b → p) ∧ (¬k → ¬l) ∧ (p → ¬l))

theorem criterion (b k p : Prop) :
    test «rabbi-yehudah-b-ilai» b k True p ↔ ¬b ∧ k ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (b : Prop) :
    test «rabbi-yehudah-b-ilai» b False False True ∧ test «rabbi-yehudah-b-ilai» b False False False ↔ ¬b := by
  simp [test] at * <;> grind

end Talmud.TemporaryKnotImplication
