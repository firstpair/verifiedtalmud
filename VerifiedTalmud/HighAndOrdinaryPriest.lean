import VerifiedTalmud.Catalog
/-! 12b:5–6. Three offerings head the list. The Yom Kippur service. -/
namespace Talmud.HighAndOrdinaryPriest
open Catalog

def paragraph5 : List String := ["דתניא", "דברים", "שבין", "כהן", "גדול", "לכהן", "הדיוט", "אלו", "הם", "פר", "הבא", "על", "כל", "המצות", "ופר", "יוה\"כ", "ועשירית", "האיפה", "ולא", "פורע", "ולא", "פורם", "אבל", "הוא", "פורם", "מלמטה", "וההדיוט", "מלמעלה", "ואין", "מטמא", "לקרובים", "ומוזהר", "על", "הבתולה", "ואסור", "באלמנה", "ומחזיר", "את", "הרוצח"]
def paragraph6 : List String := ["ומקריב", "אונן", "ואינו", "אוכל", "[ואינו", "חולק]", "מקריב", "חלק", "בראש", "ונוטל", "חלק", "בראש", "ומשמש", "בשמונה", "כלים", "וכל", "עבודת", "יום", "הכפורים", "אינה", "כשרה", "אלא", "בו", "ופטור", "על", "טומאת", "מקדש", "וקדשיו"]

def words : List String := paragraph5 ++ paragraph6
abbrev onlyHigh2673 : List String := ["bull for mitzvot","Yom Kippur bull","tenth of an epha"]

theorem textualCase  :
    ((words.drop 1).take 13 = ["דברים", "שבין", "כהן", "גדול", "לכהן", "הדיוט", "אלו", "הם", "פר", "הבא", "על", "כל", "המצות"]) ∧
    (onlyHigh2673.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 54).take 8 = ["וכל", "עבודת", "יום", "הכפורים", "אינה", "כשרה", "אלא", "בו"]) ∧
    (onlyHigh2673.head? = some "bull for mitzvot") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HighAndOrdinaryPriest
