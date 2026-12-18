import VerifiedTalmud.Catalog
/-! 15a:8–9. The flag says whether it is on an incline. The explanation is refuted. -/
namespace Talmud.BloodOnAnIncline
open Catalog

def paragraph8 : List String := ["לבראי", "נפיק", "לגואי", "לא", "עייל", "במקום", "מדרון", "איבעית", "אימא", "בגומא", "ואיבעית", "אימא", "בסמיכא"]
def paragraph9 : List String := ["ואיכפל", "תנא", "לאשמועינן", "כל", "הני", "ועוד", "אדתני", "באידך", "פירקין", "נשפך", "על", "הרצפה", "ואספו", "פסול", "ליפלוג", "בדידיה", "במה", "דברים", "אמורים", "כשיצא", "לחוץ", "אבל", "נכנס", "לפנים", "פסול", "תיובתא"]

def words : List String := paragraph8 ++ paragraph9
abbrev onlyOutward2707 (incline : Bool) : Bool := incline

theorem textualCase  :
    ((words.drop 0).take 5 = ["לבראי", "נפיק", "לגואי", "לא", "עייל"]) ∧
    (onlyOutward2707 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 1 = ["תיובתא"]) ∧
    (onlyOutward2707 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodOnAnIncline
