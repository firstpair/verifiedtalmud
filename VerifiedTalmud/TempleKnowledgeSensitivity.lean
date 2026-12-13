import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 14b:16-17. The initial knowledge question is tested against Rabbi Akiva, Rabbi Yishmael and Rabbi Yehuda HaNasi.
MODEL: Holding later conditions fixed, the Temple lapse is excluded under the first, independent of initial knowledge under the second, and dependent under the third. Leave the teaching about location unresolved.
-/
namespace Talmud.TempleKnowledgeSensitivity
open Catalog

def test (v : Person) (k : Prop) := v=«rabbi-yishmael-b-elisha» ∨ v=«rabi» ∧ k

theorem criterion (x : Person) :
    (test «rabbi-akiva» True ↔ test «rabbi-akiva» False) ∧ (test «rabbi-yishmael-b-elisha» True ↔ test «rabbi-yishmael-b-elisha» False) ∧ ((test x True ∧ ¬test x False) ↔ x=«rabi») := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»,«rabi»] at * <;> grind

theorem boundary (e l : Prop) (h : l → e) :
    ¬(test «rabi» e ↔ test «rabi» l) ↔ (e ∧ ¬l ∧ test «rabbi-yishmael-b-elisha» l ∧ ¬test «rabbi-akiva» e) := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»,«rabi»] at * <;> grind

end Talmud.TempleKnowledgeSensitivity
