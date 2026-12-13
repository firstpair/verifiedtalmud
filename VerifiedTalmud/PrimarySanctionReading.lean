import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 7b:19-22. Rav Nahman and Rav Ashi give different ways to preserve the stated contrast between Yom Kippur and Shabbat.
MODEL: Compare excluding any competing judicial consequence with comparing primary classifications alone. Model an objection to using the contrast as proof against the proposed exemption, without deciding liability.
-/
namespace Talmud.PrimarySanctionReading
open Catalog

def test (v : Person) (c p : Prop) := v=«rav-nachman-b-yaakov» ∧ ¬c ∨ v=«rav-ashi» ∧ p

theorem criterion (c p : Prop) :
    test «rav-ashi» c p ∧ ¬test «rav-nachman-b-yaakov» c p ↔ c ∧ p := by
  simp [test,«rav-nachman-b-yaakov»,«rav-ashi»] at * <;> grind

theorem boundary (c p : Prop) :
    test «rav-nachman-b-yaakov» c p ∧ test «rav-ashi» c p ↔ ¬c ∧ p := by
  simp [test,«rav-nachman-b-yaakov»,«rav-ashi»] at * <;> grind

end Talmud.PrimarySanctionReading
