import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:4:3. Rabbi Jeremiah considers limiting seasonal reliance to teruma prepared to the sacred standard.
MODEL: Contrast that proposal with the broader reply including its own standard during the pressing season. Treat season and preparation separately without harmonizing the later examples.
-/
namespace Talmud.PressSeasonScope
open Catalog

def test (v : Person) (b s h : Prop) := v=«rabbi-yirmeyah» ∧ (s ∧ (b → h))

theorem criterion (s h : Prop) :
    test «rabbi-yirmeyah» False s h ∧ ¬test «rabbi-yirmeyah» True s h ↔ s ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (b s : Prop) :
    test «rabbi-yirmeyah» b s True ∧ ¬test «rabbi-yirmeyah» b s False ↔ b ∧ s := by
  simp [test] at * <;> grind

end Talmud.PressSeasonScope
