import VerifiedTalmud.Catalog
/-! 113a:14. Shabbat clothes should differ from weekday clothes, as Rabbi Yoḥanan called his garments “my honorers”. Your own affairs are forbidden on Shabbat, heaven’s affairs are permitted; the flags mark one’s own affairs and a heavenly purpose. -/
namespace Talmud.MyHonorers
open Catalog

def words : List String := ["(ישעיהו", "נח,", "יג)", "וכבדתו", "מעשות", "דרכיך", "וכבדתו", "שלא", "יהא", "מלבושך", "של", "שבת", "כמלבושך", "של", "חול", "וכי", "הא", "דרבי", "יוחנן", "קרי", "למאניה", "מכבדותי", "מעשות", "דרכיך", "שלא", "יהא", "הילוכך", "של", "שבת", "כהילוכך", "של", "חול", "ממצוא", "חפצך", "חפציך", "אסורין", "חפצי", "שמים", "מותרין", "ודבר", "דבר"]

abbrev allowed (ownAffairs heavenly : Bool) : Bool := heavenly || !ownAffairs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 8 = ["שלא", "יהא", "מלבושך", "של", "שבת", "כמלבושך", "של", "חול"]) ∧
    (allowed false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 5 = ["חפציך", "אסורין", "חפצי", "שמים", "מותרין"]) ∧
    (allowed true false = false ∧ allowed true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MyHonorers
