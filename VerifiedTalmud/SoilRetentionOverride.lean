import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 3:7:3. Rabbi Hiyya reports Rabbi Yohanan’s fence distinction qualified by the public hazard case.
MODEL: Restrict to a public boundary on the Sabbatical year and the later soil-retention qualification. Do not carry the exception over to the festival.
-/
namespace Talmud.SoilRetentionOverride
open Catalog

def test (v w : Person) (s h : Prop) := v=«rabbi-chiyya» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬s ∨ h)

theorem criterion (s h : Prop) :
    test «rabbi-chiyya» «rabbi-yochanan-b-napacha» s h ∧ ¬test «rabbi-chiyya» «rabbi-yochanan-b-napacha» s False ↔ s ∧ h := by
  simp [test,«rabbi-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s h : Prop) :
    test «rabbi-chiyya» «rabbi-yochanan-b-napacha» s h ∧ test «rabbi-chiyya» «rabbi-yochanan-b-napacha» (¬s) h ↔ h := by
  simp [test,«rabbi-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SoilRetentionOverride
