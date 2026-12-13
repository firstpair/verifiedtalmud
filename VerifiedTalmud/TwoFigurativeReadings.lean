import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 63b:19. Rabbi Eliezer and Rabbi Elazar ben Azarya apply different analogies to the same omission.
MODEL: Formalize one-way figurative implications only. Neither analogy is an assertion of a literal act.
-/
namespace Talmud.TwoFigurativeReadings
open Catalog

def test (v : Person) (o g h : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (o → g) ∨ v=«rabbi-elazar-b-azaryah» ∧ (o → h)

theorem criterion (o g h : Prop) :
    test «rabbi-eliezer-b-hyrcanus» o g h ∧ test «rabbi-elazar-b-azaryah» o g h ↔ (¬g ∨ ¬h → ¬o) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-elazar-b-azaryah»] at * <;> grind

theorem boundary (g h : Prop) :
    test «rabbi-eliezer-b-hyrcanus» True g h ∧ ¬test «rabbi-elazar-b-azaryah» True g h ↔ g ∧ ¬h := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-elazar-b-azaryah»] at * <;> grind

end Talmud.TwoFigurativeReadings
