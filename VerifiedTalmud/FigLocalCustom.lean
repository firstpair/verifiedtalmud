import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:3:1. Rabbi Yehuda considers local practice and Rabbi Shimon permits care on the tree.
MODEL: Compare the stated permission for attached figs with Rabbi Yehuda’s locality test. Leave detached fruit outside the domain.
-/
namespace Talmud.FigLocalCustom
open Catalog

def test (v : Person) (t c : Prop) := t ∧ (v=«rabbi-yehudah-b-ilai» ∧ ¬c ∨ v=«shimon-bar-yochai»)

theorem criterion (t c : Prop) :
    test «shimon-bar-yochai» t c ∧ ¬test «rabbi-yehudah-b-ilai» t c ↔ t ∧ c := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (t : Prop) :
    test «rabbi-yehudah-b-ilai» t False ∧ ¬test «rabbi-yehudah-b-ilai» t True ∧ test «shimon-bar-yochai» t True ↔ t := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.FigLocalCustom
