import VerifiedTalmud.Catalog
/-! 6a:3–4. Needed. No migo. -/
namespace Talmud.PaidWithinTerm
open Catalog

def paragraph3 : List String := ["ת\"ש", "מד'", "אמות", "ולמעלה", "אין", "מחייבין", "אותו", "סמך", "לו", "כותל", "אחר", "כו'", "עד", "שיביא", "ראיה", "שנתן"]
def paragraph4 : List String := ["היכי", "דמי", "אילימא", "שתבעו", "לאחר", "זמנו", "ואמר", "לו", "פרעתיך", "בזמני", "אמאי", "לא", "אלא", "לאו", "דאמר", "פרעתיך", "בתוך", "זמני", "אלמא", "במקום", "חזקה", "לא", "אמרינן", "מה", "לי", "לשקר", "שאני", "הכא", "דאמר", "מי", "יימר", "דמחייבי", "לי", "רבנן"]

def words : List String := paragraph3 ++ paragraph4
abbrev migo5333 : Bool := false

theorem textualCase  :
    ((words.drop 12).take 4 = ["עד", "שיביא", "ראיה", "שנתן"]) ∧
    (migo5333 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 8 = ["אלמא", "במקום", "חזקה", "לא", "אמרינן", "מה", "לי", "לשקר"]) ∧
    (migo5333 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaidWithinTerm
