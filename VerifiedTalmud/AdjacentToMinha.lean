import VerifiedTalmud.Catalog
/-! 9b:1–2. The flag says whether it is the lesser minḥa. The lesser one. -/
namespace Talmud.AdjacentToMinha
open Catalog

def paragraph1 : List String := ["מתני׳", "לא", "ישב", "אדם", "לפני", "הספר", "סמוך", "למנחה", "עד", "שיתפלל", "לא", "יכנס", "אדם", "למרחץ", "ולא", "לבורסקי", "ולא", "לאכול", "ולא", "לדין", "ואם", "התחילו", "אין", "מפסיקין", "מפסיקין", "(לקרות", "ק\"ש)", "ואין", "מפסיקין", "לתפלה:"]
def paragraph2 : List String := ["גמ׳", "הי", "סמוך", "למנחה", "אילימא", "למנחה", "גדולה", "אמאי", "לא", "האיכא", "שהות", "ביום", "טובא", "אלא", "סמוך", "למנחה", "קטנה"]

def words : List String := paragraph1 ++ paragraph2
abbrev restricted2689 (lesser : Bool) : Bool := lesser

theorem textualCase  :
    ((words.drop 1).take 9 = ["לא", "ישב", "אדם", "לפני", "הספר", "סמוך", "למנחה", "עד", "שיתפלל"]) ∧
    (restricted2689 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 4 = ["אלא", "סמוך", "למנחה", "קטנה"]) ∧
    (restricted2689 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdjacentToMinha
