import VerifiedTalmud.Catalog
/-! 29a:27–28. Compare the final four words in reverse order. Both cases conclude with the teasing reply and exemption. The request for an acknowledgment before named witnesses lengthens the second account. Its conclusion remains the same. -/
namespace Talmud.HiddenWitnessesAndTheTeasingReply
open Catalog

def paragraph27 : List String := ["תניא", "נמי", "הכי", "מנה", "לי", "בידך", "אמר", "לו", "הן", "למחר", "אמר", "לו", "תנהו", "לי", "אמר", "לו", "משטה", "אני", "בך", "פטור"]
def paragraph28 : List String := ["ולא", "עוד", "אלא", "אפילו", "הכמין", "לו", "עדים", "אחורי", "גדר", "ואמר", "לו", "מנה", "לי", "בידך", "אמר", "לו", "הן", "רצונך", "שתודה", "בפני", "פלוני", "ופלוני", "אמר", "לו", "מתיירא", "אני", "שמא", "תכפיני", "לדין", "למחר", "אמר", "לו", "תניהו", "לי", "אמר", "לו", "משטה", "אני", "בך", "פטור"]

def words : List String := paragraph27 ++ paragraph28
abbrev ending106 (hidden : Bool) := if hidden then paragraph28.reverse.take 4 else paragraph27.reverse.take 4

theorem textualCase  :
    ((words.drop 3).take 6 = ["מנה", "לי", "בידך", "אמר", "לו", "הן"] ∧
     (words.drop 16).take 4 = ["משטה", "אני", "בך", "פטור"] ∧
     (words.drop 23).take 6 = ["אפילו", "הכמין", "לו", "עדים", "אחורי", "גדר"] ∧
     (words.drop 56).take 4 = ["משטה", "אני", "בך", "פטור"]) ∧
    (ending106 true = ending106 false ∧ (ending106 false).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 6).take 3 = ["אמר", "לו", "הן"] ∧
     (words.drop 37).take 5 = ["רצונך", "שתודה", "בפני", "פלוני", "ופלוני"] ∧
     (words.drop 44).take 5 = ["מתיירא", "אני", "שמא", "תכפיני", "לדין"] ∧
     (words.drop 56).take 4 = ["משטה", "אני", "בך", "פטור"]) ∧
    ((if h then paragraph28 else paragraph27).length > paragraph27.length ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HiddenWitnessesAndTheTeasingReply
