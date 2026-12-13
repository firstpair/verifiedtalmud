import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 2:1:2. Rabbi Hiyya bar Abba invokes exile and Rabbi Yehoshua ben Levi a public appeal after unanswered private prayer.
MODEL: Separate the symbolic move from the antecedents of the public appeal.
-/
namespace Talmud.PlazaPrayerReasons
open Catalog

def test (v : Person) (e u p : Prop) := v=«rabbi-chiyya-b-abba» ∧ e ∨ v=«rabbi-yehoshua-b-levi» ∧ u ∧ p

theorem criterion (e u p : Prop) :
    test «rabbi-chiyya-b-abba» e u p ∧ ¬test «rabbi-yehoshua-b-levi» e u p ↔ e ∧ (¬u ∨ ¬p) := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (e u : Prop) :
    test «rabbi-chiyya-b-abba» e u True ∧ test «rabbi-yehoshua-b-levi» e u True ∧ ¬test «rabbi-yehoshua-b-levi» e u False ↔ e ∧ u := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.PlazaPrayerReasons
