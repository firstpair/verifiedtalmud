import VerifiedTalmud.Catalog
/-! 48b:8, 48b:12. Assume contact with wine causes darkening. In one ordinary service and one reversed service the basin exposed to wine changes, since the exchange of contents is valid. After the damaged corner, record a visible defect and fitness for service in that order. Covering with salt can remove the visible defect without repairing the legal deficiency. -/
namespace Talmud.DarkBasinsAndSaltPatch
open Catalog

def paragraph8 : List String := ["אלא", "שהיו", "משחירין:", "בשלמא", "דיין", "משחיר", "דמיא", "אמאי", "משחיר", "כיון", "דאמר", "מר", "עירה", "של", "מים", "לתוך", "של", "יין", "ושל", "יין", "לתוך", "של", "מים", "יצא", "של", "מים", "אתי", "לאשחורי:"]
def paragraph12 : List String := ["מערבו", "של", "מים:", "ת\"ר", "מעשה", "בצדוקי", "אחד", "שניסך", "על", "גבי", "רגליו", "ורגמוהו", "כל", "העם", "באתרוגיהן", "ואותו", "היום", "נפגמה", "קרן", "המזבח", "והביאו", "בול", "של", "מלח", "וסתמוהו", "לא", "מפני", "שהוכשר", "לעבודה", "אלא", "מפני", "שלא", "יראה", "מזבח", "פגום"]

def words : List String := paragraph8 ++ paragraph12
def context48bp1 : List String := ["כמין", "שני", "חוטמין", "דקין", "(ואחד)", "מעובה", "ואחד", "דק", "כדי", "שיהו", "שניהם", "כלין", "בבת", "אחת", "מערבו", "של", "מים", "מזרחו", "של", "יין", "עירה", "של", "מים", "לתוך", "של", "יין", "ושל", "יין", "לתוך", "של", "מים", "יצא"]
def wineExposure (designatedForWine switched : Bool) := designatedForWine != switched
def patch (salt : Bool) := (!salt,false)

theorem switched (basin : Bool) :
    ((words.drop 18).take 10 = ["ושל", "יין", "לתוך", "של", "מים", "יצא", "של", "מים", "אתי", "לאשחורי:"]) ∧
    (((context48bp1.drop 14).take 6 = ["מערבו", "של", "מים", "מזרחו", "של", "יין"]) ∧ (wineExposure basin true ≠ wineExposure basin false ∧ wineExposure false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases basin <;> decide

theorem saltBlock  :
    ((words.drop 53).take 10 = ["לא", "מפני", "שהוכשר", "לעבודה", "אלא", "מפני", "שלא", "יראה", "מזבח", "פגום"]) ∧
    (patch false = (true,false) ∧ patch true = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DarkBasinsAndSaltPatch
