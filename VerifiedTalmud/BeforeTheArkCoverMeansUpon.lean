import VerifiedTalmud.Catalog
/-! 55a:4–5. The first flag marks blood sprinkled where the verse says “upon”, the second a “before” juxtaposed with “upon”. Through the juxtaposition “before” would also mean on the Ark Cover itself. The school of Rabbi Eliezer ben Ya’akov (left unnamed: the catalog’s two entries cannot yet be told apart) teaches that “before” means the east side, not on the cover. -/
namespace Talmud.BeforeTheArkCoverMeansUpon
open Catalog

def paragraph4 : List String := ["אדרבה", "לא", "יאמר", "למעלה", "בפר", "דלא", "צריך", "דגמר", "ממעלה", "דשעיר", "למה", "נאמר", "לאקושי", "לפני", "לעל", "מה", "על", "על", "ממש", "אף", "לפני", "על", "ממש"]
def paragraph5 : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "למטה", "דשעיר", "לאקושי", "למעלה", "דפר", "מיבעי", "ליה", "לכדתנא", "דבי", "רבי", "אליעזר", "בן", "יעקב", "דתנא", "דבי", "רבי", "אליעזר", "בן", "יעקב", "(ויקרא", "טז,", "יד)", "על", "פני", "הכפורת", "קדמה", "זה", "בנה", "אב", "כל", "מקום", "שנאמר", "פני", "אינו", "אלא", "קדים", "אלא", "אי", "אמרת", "למעלה", "דפר", "לאקושי", "למטה", "דשעיר", "למאי", "אתא"]

def words : List String := paragraph4 ++ paragraph5
abbrev touchesCover (statedUpon juxtaposedWithUpon : Bool) : Bool := statedUpon || juxtaposedWithUpon

theorem textualCase (x : Bool) :
    ((words.drop 15).take 8 = ["מה", "על", "על", "ממש", "אף", "לפני", "על", "ממש"]) ∧
    (touchesCover false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (j : Bool) :
    ((words.drop 57).take 7 = ["כל", "מקום", "שנאמר", "פני", "אינו", "אלא", "קדים"]) ∧
    (touchesCover false false = false ∧ touchesCover true j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.BeforeTheArkCoverMeansUpon
