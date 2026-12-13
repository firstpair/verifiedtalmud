import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:1:19. Rabbi Yohanan distinguishes release from acquisition and locates the brothers’ remaining liability under the deceased.
MODEL: Test the proposed competing titles only. Let a mean acquisition, x the title based on the person releasing, y the deceased’s title. Require x to depend on a and at least one ground of liability.
-/
namespace Talmud.ReleaseNotAcquisition
open Catalog

def test (v : Person) (a x y : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((x → a) ∧ (x ∨ y))

theorem criterion (x y : Prop) :
    test «rabbi-yochanan-b-napacha» False x y ↔ ¬x ∧ y := by
  simp [test] at * <;> grind

theorem boundary (a y : Prop) :
    test «rabbi-yochanan-b-napacha» a True y ∧ ¬test «rabbi-yochanan-b-napacha» a False y ↔ a ∧ ¬y := by
  simp [test] at * <;> grind

end Talmud.ReleaseNotAcquisition
