import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 15a:10. Rabbi Yehuda ascribes the roof decree to Shammai’s school alone and Rabbi Meir denies a dispute here.
MODEL: Model the attributed relation between the schools, without inferring the content of a common position from agreement alone.
-/
namespace Talmud.RoofSchoolDisagreement
open Catalog

def test (v : Person) (s h : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ s ∧ ¬h) ∨ (v=«rabbi-meir» ∧ (s ↔ h))

theorem criterion (s h : Prop) :
    (¬test «rabbi-yehudah-b-ilai» s h ∧ ¬test «rabbi-meir» s h) ↔ h ∧ ¬s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem boundary (s h : Prop) (q : test «rabbi-yehudah-b-ilai» s h) :
    test «rabbi-meir» s (¬h) ∧ test «rabbi-meir» (¬s) h ∧ ¬test «rabbi-meir» s h := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.RoofSchoolDisagreement
