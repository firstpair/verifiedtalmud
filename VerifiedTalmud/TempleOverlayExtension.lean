import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 30b:14-15. Rav Hisda identifies the expansive view with Rabbi Yose son of Rabbi Yehuda’s rule on gold plating even behind the sanctuary.
MODEL: Contrast a restriction covering all overlays with one confined to visible ones. The latter is an analytical alternative.
-/
namespace Talmud.TempleOverlayExtension
open Catalog

def test (v : Person) (g b : Prop) := v=«rav-chisda» ∧ g ∨ v=«rabbi-yose-b-yehudah» ∧ g ∧ b

theorem criterion (g b : Prop) :
    test «rav-chisda» g b ∧ ¬test «rabbi-yose-b-yehudah» g b ↔ g ∧ ¬b := by
  simp [test,«rav-chisda»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (g b : Prop) :
    test «rabbi-yose-b-yehudah» g b ↔ test «rav-chisda» g b ∧ ¬(g ∧ ¬b) := by
  simp [test,«rav-chisda»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.TempleOverlayExtension
