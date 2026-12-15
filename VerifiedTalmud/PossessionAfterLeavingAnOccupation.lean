import VerifiedTalmud.Catalog
/-! 47a:7–8. Apply the same eligibility test to craft and sharecropping. Assume no waiver and hold other requirements for possession fixed. Treat separation as ending the special relationship. Compare ordinary eligibility with the suggested waiver of unauthorized use. -/
namespace Talmud.PossessionAfterLeavingAnOccupation
open Catalog

def paragraph7 : List String := ["תנו", "רבנן", "אומן", "אין", "לו", "חזקה", "ירד", "מאומנותו", "יש", "לו", "חזקה", "אריס", "אין", "לו", "חזקה", "ירד", "מאריסותו", "יש", "לו", "חזקה", "בן", "שחלק", "ואשה", "שנתגרשה", "הרי", "הן", "כשאר", "כל", "אדם"]
def paragraph8 : List String := ["בשלמא", "בן", "שחלק", "איצטריך", "סלקא", "דעתך", "אמינא", "אחולי", "אחיל", "גביה", "קמ\"ל", "דלא", "אלא", "אשה", "שנתגרשה", "פשיטא", "לא", "צריכא"]

def words : List String := paragraph7 ++ paragraph8
abbrev ordinaryStatus (active waived : Bool) := !active && !waived

theorem textualCase (a : Bool) :
    ((words.drop 2).take 9 = ["אומן", "אין", "לו", "חזקה", "ירד", "מאומנותו", "יש", "לו", "חזקה"] ∧
     (words.drop 11).take 9 = ["אריס", "אין", "לו", "חזקה", "ירד", "מאריסותו", "יש", "לו", "חזקה"]) ∧
    (ordinaryStatus a false = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 20).take 9 = ["בן", "שחלק", "ואשה", "שנתגרשה", "הרי", "הן", "כשאר", "כל", "אדם"] ∧
     (words.drop 36).take 5 = ["אחולי", "אחיל", "גביה", "קמ\"ל", "דלא"]) ∧
    (ordinaryStatus false false = true ∧ ordinaryStatus false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PossessionAfterLeavingAnOccupation
