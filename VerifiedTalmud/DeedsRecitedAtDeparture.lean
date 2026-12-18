import VerifiedTalmud.Catalog
/-! 11a:13. His deeds are listed before him with place and day; the flag says whether he signs. He signs, confirming the record, so it stands. -/
namespace Talmud.DeedsRecitedAtDeparture
open Catalog

def words : List String := ["צדיק", "וישר", "הוא", "(אמרו", "בשעת)", "פטירתו", "של", "אדם", "לבית", "עולמו", "כל", "מעשיו", "(נפטרין)", "לפניו", "ואומרים", "לו", "כך", "וכך", "עשית", "במקום", "פלוני", "ביום", "פלוני", "והוא", "אומר", "(הין)", "ואומרים", "לו", "חתום", "וחותם", "שנאמר", "(איוב", "לז,", "ז)", "ביד", "כל", "אדם", "יחתום", "ולא", "עוד", "אלא", "שמצדיק", "עליו", "את", "הדין", "ואומר", "להם", "יפה", "דנתוני", "לקיים", "מה", "שנאמר", "(תהלים", "נא,", "ו)", "למען", "תצדק", "בדברך"]

abbrev confirmed2385 (signs : Bool) : Bool := signs

theorem textualCase  :
    ((words.drop 10).take 13 = ["כל", "מעשיו", "(נפטרין)", "לפניו", "ואומרים", "לו", "כך", "וכך", "עשית", "במקום", "פלוני", "ביום", "פלוני"]) ∧
    (confirmed2385 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 4 = ["ואומרים", "לו", "חתום", "וחותם"]) ∧
    (confirmed2385 true = true ∧ confirmed2385 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeedsRecitedAtDeparture
