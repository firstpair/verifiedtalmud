import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 42b:4-5. Rav Yosef’s proposal distinguishes vessels. Two transmissions of Rabbi Ḥiyya instead say both cook salt or neither does.
MODEL: Test the competing reports, without selecting a version.
-/
namespace Talmud.SaltReports
open Catalog

def test (v : Person) (secondVersion primary : Prop) := if v=«rav-yosef-b-chiyya» then primary else ¬secondVersion

theorem diagnose (s p : Prop) :
    ¬(test «rav-yosef-b-chiyya» s p ↔ test «rabbi-chiyya» s p) ↔ (p ↔ s) := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-chiyya»] at * <;> grind

theorem orthogonal (s p : Prop) :
    (test «rav-yosef-b-chiyya» s p ↔ test «rav-yosef-b-chiyya» (¬s) p) ∧ ¬(test «rabbi-chiyya» s p ↔ test «rabbi-chiyya» (¬s) p) := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-chiyya»] at * <;> grind

end Talmud.SaltReports
