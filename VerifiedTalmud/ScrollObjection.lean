import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 103a:16-18. Rav Yosef distinguishes sacred rabbinic restrictions by place. Abaye replies that the retained scroll is outside that restriction.
MODEL: Fix the karmelit threshold. Test when a permitted action outside could serve as a counterexample.
-/
namespace Talmud.ScrollObjection
open Catalog

def test (v : Person) (restricted held : Prop) := (v=«rav-yosef-b-chiyya» ∧ restricted) ∨ (v=«abaye» ∧ (held → ¬restricted))

theorem outside (r h : Prop) :
    (test «rav-yosef-b-chiyya» r h ∧ test «abaye» r h) ↔ r ∧ ¬h := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem dismiss (r h : Prop) (h' : test «abaye» r h) (k : h) :
    ¬test «rav-yosef-b-chiyya» r h ∧ ¬test «rav-yosef-b-chiyya» r False := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.ScrollObjection
