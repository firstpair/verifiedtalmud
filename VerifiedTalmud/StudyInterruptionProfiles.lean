import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 11a:8-9. Rabbi Yohanan distinguishes full-time scholars such as Rabbi Shimon bar Yohai from ordinary scholars and the year-intercalation teaching adds a special case.
MODEL: Record interruption for Shema and prayer. The intercalation session takes precedence over the ordinary study distinction.
-/
namespace Talmud.StudyInterruptionProfiles
open Catalog

def test (v w : Person) (c u s p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«shimon-bar-yochai» ∧ ((s ↔ ¬c) ∧ (p ↔ ¬c ∧ ¬u))

theorem criterion (c u s p : Prop) (h : test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» c u s p) :
    (p → s) ∧ ((s ∧ ¬p) ↔ ¬c ∧ u) := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (c u s : Prop) :
    (test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» c u s s) ↔ ((c ∧ ¬s) ∨ (¬c ∧ ¬u ∧ s)) := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

end Talmud.StudyInterruptionProfiles
