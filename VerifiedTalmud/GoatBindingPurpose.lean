import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 53b:14. Rabbi Yose excludes bound goats while Rabbi Yehuda distinguishes the purpose.
MODEL: Record a proposed permission verdict for a goat bound for one of the two stated purposes. Drying is represented by true and milking by false.
-/
namespace Talmud.GoatBindingPurpose
open Catalog

def test (v : Person) (d p : Prop) := (v=«rabbi-yose-b-chalafta» ∧ ¬p) ∨ (v=«rabbi-yehudah-b-ilai» ∧ (p ↔ d))

def attribution14 : List String := ["רב", "יוסף", "אמר", "תנאי", "שקלת", "מעלמא", "תנאי", "היא", "דתנן", "העזים", "יוצאות", "צרורות", "רבי", "יוסי", "אוסר", "בכלן", "חוץ", "מן", "הרחילות", "הכבונות", "ר'", "יהודה", "אומר", "עזים", "יוצאות", "צרורות", "ליבש", "אבל", "לא", "ליחלב"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution14.drop 0).take 2 = ["רב", "יוסף"]) else
  false

theorem criterion (d p : Prop) :
    (participant «rav-yosef-b-chiyya» = true) ∧
    (test «rabbi-yehudah-b-ilai» d p ∧ ¬test «rabbi-yose-b-chalafta» d p ↔ d ∧ p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (d p : Prop) :
    (participant «rav-yosef-b-chiyya» = true) ∧
    ((test «rabbi-yose-b-chalafta» d p ∧ test «rabbi-yehudah-b-ilai» d p) ↔ ¬d ∧ ¬p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.GoatBindingPurpose
