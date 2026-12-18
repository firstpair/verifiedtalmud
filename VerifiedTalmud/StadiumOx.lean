import VerifiedTalmud.Catalog
/-! 39a:6–7. The flag says whether others provoked it. “Gores”, not made to gore. -/
namespace Talmud.StadiumOx
open Catalog

def paragraph6 : List String := ["שור", "האצטדין", "אינו", "חייב", "מיתה", "שנאמר", "(שמות", "כא,", "כח)", "כי", "יגח", "ולא", "שיגיחוהו:"]
def paragraph7 : List String := ["גמ׳", "הא", "גופא", "קשיא", "אמרת", "שור", "של", "חרש", "שוטה", "וקטן", "שנגח", "שור", "של", "פקח", "פטור", "אלמא", "אין", "מעמידין", "אפוטרופוס", "לתם", "לגבות", "מגופו", "אימא", "סיפא", "שור", "של", "חרש", "שוטה", "וקטן", "שנגח", "ב\"ד", "מעמידין", "להם", "אפוטרופוס", "ומעידין", "להם", "בפני", "אפוטרופוס", "אלמא", "מעמידין", "להם", "אפוטרופוס", "לתם", "לגבות", "מגופו"]

def words : List String := paragraph6 ++ paragraph7
abbrev executed3320 (provoked : Bool) : Bool := !provoked

theorem textualCase  :
    ((words.drop 0).take 5 = ["שור", "האצטדין", "אינו", "חייב", "מיתה"]) ∧
    (executed3320 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["כי", "יגח", "ולא", "שיגיחוהו:"]) ∧
    (executed3320 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StadiumOx
