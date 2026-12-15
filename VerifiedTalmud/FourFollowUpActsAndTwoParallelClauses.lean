import VerifiedTalmud.Catalog
/-! 53b:1–3. Rows distinguish halitza from consummation and columns distinguish betrothal from a bill of divorce. Encode the proposed decrees before their rejection. For a fixed follow-up act switch the preceding event. Exactly one of the two entries is motivated by its own proposed decree. -/
namespace Talmud.FourFollowUpActsAndTwoParallelClauses
open Catalog

def paragraph1 : List String := ["חלץ", "ועשה", "מאמר", "ונתן", "וכו':", "בשלמא", "חלץ", "ועשה", "מאמר", "איצטריך", "סד\"א", "נגזור", "מאמר", "דבתר", "חליצה", "אטו", "מאמר", "דקמי", "חליצה", "קמ\"ל", "דלא", "גזרינן", "אלא", "חלץ", "ונתן", "גט", "למה", "לי"]
def paragraph2 : List String := ["ולטעמיך", "אימא", "סיפא", "בעל", "ועשה", "מאמר", "בעל", "ונתן", "גט", "בשלמא", "בעל", "ונתן", "גט", "איצטריך", "סד\"א", "נגזור", "גט", "דבתר", "בעילה", "אטו", "גט", "דקמי", "בעילה", "קמ\"ל", "דלא", "גזרינן", "אבל", "בעל", "ועשה", "מאמר", "למה", "לי"]
def paragraph3 : List String := ["אלא", "איידי", "דתנא", "חלץ", "ועשה", "מאמר", "תנא", "נמי", "בעל", "ועשה", "מאמר", "ואיידי", "דבעי", "למיתני", "בעל", "ונתן", "גט", "תנא", "נמי", "חלץ", "ונתן", "גט:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev independentConcern (halitza betrothal : Bool) := halitza == betrothal

theorem textualCase (h : Bool) :
    ((words.drop 10).take 5 = ["סד\"א", "נגזור", "מאמר", "דבתר", "חליצה"] ∧
     (words.drop 42).take 5 = ["סד\"א", "נגזור", "גט", "דבתר", "בעילה"]) ∧
    (independentConcern h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h b : Bool) :
    ((words.drop 61).take 10 = ["איידי", "דתנא", "חלץ", "ועשה", "מאמר", "תנא", "נמי", "בעל", "ועשה", "מאמר"] ∧
     (words.drop 77).take 5 = ["תנא", "נמי", "חלץ", "ונתן", "גט:"]) ∧
    (independentConcern h b = !independentConcern (!h) b) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.FourFollowUpActsAndTwoParallelClauses
