import VerifiedTalmud.Catalog
/-! 111b:5. The attribute of justice. Gehenna. -/
namespace Talmud.PukahIsGehenna
open Catalog

def words : List String := ["אמרה", "מדת", "הדין", "לפני", "הקב\"ה", "רבש\"ע", "מה", "נשתנו", "אלו", "מאלו", "אמר", "לה", "(ישעיהו", "כח,", "ז)", "וגם", "אלה", "ביין", "שגו", "ובשכר", "תעו", "[וגו']", "פקו", "פליליה", "ואין", "פוקה", "אלא", "גיהנם", "שנאמר", "(שמואל", "א", "כה,", "לא)", "לא", "תהיה", "זאת", "לך", "לפוקה", "ואין", "פלילה", "אלא", "דיינין", "שנאמר", "(שמות", "כא,", "כב)", "ונתן", "בפלילים:"]

abbrev pukah3476 : String := "Gehenna"

theorem textualCase  :
    ((words.drop 0).take 5 = ["אמרה", "מדת", "הדין", "לפני", "הקב\"ה"]) ∧
    (pukah3476 = "Gehenna") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 4 = ["ואין", "פוקה", "אלא", "גיהנם"]) ∧
    (pukah3476 = "Gehenna") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PukahIsGehenna
