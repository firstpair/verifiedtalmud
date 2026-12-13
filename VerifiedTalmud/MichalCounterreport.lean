import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:1:4. The objection reports Michal’s practice without protest. Rabbi Abbahu’s report says the Sages objected.
MODEL: Michal identifies the subject of the objection, not its speaker. Separate the shared action from the disputed response and make no inference from practice to obligation.
-/
namespace Talmud.MichalCounterreport
open Catalog

def test (v : Person) (a p : Prop) := v=«mikhal» ∧ a ∧ ¬p ∨ v=«rabbi-abahu» ∧ a ∧ p

theorem criterion (a p : Prop) :
    (test «mikhal» a p ∨ test «rabbi-abahu» a p) ∧ ¬(test «mikhal» a p ∧ test «rabbi-abahu» a p) ↔ a := by
  simp [test,«mikhal»,«rabbi-abahu»] at * <;> grind

theorem boundary (a p : Prop) :
    test «mikhal» a p ↔ test «rabbi-abahu» a (¬p) := by
  simp [test,«mikhal»,«rabbi-abahu»] at * <;> grind

end Talmud.MichalCounterreport
