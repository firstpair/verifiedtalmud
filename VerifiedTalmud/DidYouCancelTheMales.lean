import VerifiedTalmud.Catalog
/-! 21b:1–2. Readings: 0 zakhar, 1 zekher. He taught the wrong reading; the correct is zekher. -/
namespace Talmud.DidYouCancelTheMales
open Catalog

def paragraph1 : List String := ["מאי", "טעמא", "עבדת", "הכי", "אמר", "ליה", "דכתיב", "(דברים", "כה,", "יט)", "תמחה", "את", "זכר", "עמלק", "אמר", "ליה", "והא", "אנן", "זכר", "קרינן", "א\"ל", "אנא", "זכר", "אקריון", "אזל", "שייליה", "לרביה", "אמר", "ליה", "היאך", "אקריתן", "אמר", "ליה", "זכר"]
def paragraph2 : List String := ["שקל", "ספסירא", "למיקטליה", "אמר", "ליה", "אמאי", "א\"ל", "דכתיב", "(ירמיהו", "מח,", "י)", "ארור", "עושה", "מלאכת", "ה'", "רמיה", "א\"ל", "שבקיה", "לההוא", "גברא", "דליקום", "בארור", "א\"ל", "כתיב", "(ירמיהו", "מח,", "י)", "וארור", "מונע", "חרבו", "מדם", "איכא", "דאמרי", "קטליה", "ואיכא", "דאמרי", "לא", "קטליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev reading2622 (vowel : Nat) : String := if vowel == 0 then "males" else "remembrance"

theorem textualCase  :
    ((words.drop 6).take 8 = ["דכתיב", "(דברים", "כה,", "יט)", "תמחה", "את", "זכר", "עמלק"]) ∧
    (reading2622 0 = "males") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 5 = ["ארור", "עושה", "מלאכת", "ה'", "רמיה"]) ∧
    (reading2622 1 = "remembrance") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DidYouCancelTheMales
