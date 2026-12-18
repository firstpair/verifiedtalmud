import VerifiedTalmud.Catalog
/-! 34b:13. The flag says whether it is detail then generalization. Detail then general adds to the detail. -/
namespace Talmud.GeneralAddedToDetail
open Catalog

def words : List String := ["אמר", "מר", "[אי]", "מה", "הפרט", "מפורש", "פרי", "גמור", "אף", "כל", "פרי", "גמור", "אמרת", "א\"כ", "מה", "הניח", "הכתוב", "במשמעו", "שלא", "אמרו", "ענבים", "לחים", "ויבשים", "הא", "כתיבי", "יין", "וחומץ", "הא", "כתיבי", "הא", "אין", "עליך", "לדון", "כלשון", "אחרון", "אלא", "כלשון", "ראשון", "ומאחר", "שסופינו", "לרבות", "כל", "דבר", "מה", "ת\"ל", "מחרצנים", "ועד", "זג", "לומר", "לך", "כל", "מקום", "שאתה", "מוצא", "פרט", "וכלל", "אי", "אתה", "רשאי", "למושכו", "ולדונו", "כעין", "הפרט", "אלא", "נעשה", "כלל", "מוסף", "על", "הפרט", "עד", "שיפרוט", "לך", "הכתוב"]

abbrev limited3097 (detailThenGeneral : Bool) : Bool := !detailThenGeneral

theorem textualCase  :
    ((words.drop 8).take 4 = ["אף", "כל", "פרי", "גמור"]) ∧
    (limited3097 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 50).take 13 = ["כל", "מקום", "שאתה", "מוצא", "פרט", "וכלל", "אי", "אתה", "רשאי", "למושכו", "ולדונו", "כעין", "הפרט"]) ∧
    (limited3097 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GeneralAddedToDetail
