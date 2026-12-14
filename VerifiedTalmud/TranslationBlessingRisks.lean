import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 32a:2-4. Rabbi Meir’s closing precaution extends the translation concern to blessings while Rabbi Yehuda distinguishes them.
MODEL: Test whether words might be mistaken for written Torah, restricted to these two kinds of speech. Model the precaution only when the scroll is open.
-/
namespace Talmud.TranslationBlessingRisks
open Catalog

def test (v : Person) (o t : Prop) := o ∧ (v=«rabbi-meir» ∨ v=«rabbi-yehudah-b-ilai» ∧ t)

theorem criterion (o t : Prop) :
    test «rabbi-meir» o t ∧ ¬test «rabbi-yehudah-b-ilai» o t ↔ o ∧ ¬t := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (o t : Prop) :
    test «rabbi-meir» o t ∧ test «rabbi-yehudah-b-ilai» o t ↔ o ∧ t := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.TranslationBlessingRisks
