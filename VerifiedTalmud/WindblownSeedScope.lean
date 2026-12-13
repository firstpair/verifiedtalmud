import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 5:6:2. Rabbi Zeira asks whether Rabbi Elazar’s grain-field setting is exclusive. The reply contrasts deliberate vineyard work with accidental wind drift.
MODEL: Model the question as testing two possible scopes of the exception for backward drift. The extension is not Rabbi Zeira’s ruling.
-/
namespace Talmud.WindblownSeedScope
open Catalog

def test (v : Person) (g b : Prop) := v=«rabbi-elazar-b-pedat» ∧ g ∧ b ∨ v=«rav-zera» ∧ b

theorem criterion (g b : Prop) :
    test «rav-zera» g b ∧ ¬test «rabbi-elazar-b-pedat» g b ↔ b ∧ ¬g := by
  simp [test,«rabbi-elazar-b-pedat»,«rav-zera»] at * <;> grind

theorem boundary (g b : Prop) :
    test «rabbi-elazar-b-pedat» g b ∧ test «rav-zera» g b ↔ g ∧ b := by
  simp [test,«rabbi-elazar-b-pedat»,«rav-zera»] at * <;> grind

end Talmud.WindblownSeedScope
