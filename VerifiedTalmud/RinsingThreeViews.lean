import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 147b:1. Rabbi Meir bars both temperatures, Rabbi Shimon allows both and Rabbi Yehuda permits cold alone.
MODEL: Test consistency with reported permissions for hot and cold.
-/
namespace Talmud.RinsingThreeViews
open Catalog

def test (v : Person) (h c : Prop) := v=«rabbi-meir» ∧ ¬h ∧ ¬c ∨ v=«shimon-bar-yochai» ∧ h ∧ c ∨ v=«rabbi-yehudah-b-ilai» ∧ ¬h ∧ c

theorem criterion (h c : Prop) :
    (test «rabbi-meir» h c ∨ test «shimon-bar-yochai» h c ∨ test «rabbi-yehudah-b-ilai» h c) ↔ (h → c) := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (h c : Prop) :
    test «rabbi-yehudah-b-ilai» h c ↔ ¬(h ↔ c) ∧ (h → c) := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.RinsingThreeViews
