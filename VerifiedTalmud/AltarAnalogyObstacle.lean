import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 21a:13-19. Rabbi Yishmael’s textual comparison answers the second-tithe question, and Rav Ashi identifies the shared altar feature.
MODEL: Compare two proposed routes to the Temple condition. Assume common destination and let a missing altar connection block only the common-feature inference.
-/
namespace Talmud.AltarAnalogyObstacle
open Catalog

def test (v : Person) (a x : Prop) := v=«rabbi-yishmael-b-elisha» ∧ x ∨ v=«rav-ashi» ∧ a

theorem criterion (a x : Prop) :
    test «rabbi-yishmael-b-elisha» a x ∧ ¬test «rav-ashi» a x ↔ x ∧ ¬a := by
  simp [test,«rabbi-yishmael-b-elisha»,«rav-ashi»] at * <;> grind

theorem boundary (a x : Prop) (h : test «rabbi-yishmael-b-elisha» a x ∨ test «rav-ashi» a x) :
    (test «rabbi-yishmael-b-elisha» a x ↔ test «rav-ashi» a x) ↔ a ∧ x := by
  simp [test,«rabbi-yishmael-b-elisha»,«rav-ashi»] at * <;> grind

end Talmud.AltarAnalogyObstacle
