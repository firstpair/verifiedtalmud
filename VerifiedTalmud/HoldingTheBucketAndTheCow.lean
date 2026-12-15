import VerifiedTalmud.Catalog
/-! 20b:10–12. Inside means the head and most of the body are within the enclosure. Test that condition alone with both held. Compare the two readings of the cited mishna with the bucket held. This tests their force as evidence. -/
namespace Talmud.HoldingTheBucketAndTheCow
open Catalog

def paragraph10 : List String := ["איכא", "דאמרי", "גבי", "אדם", "הא", "קאמרינן", "דסגי", "ליה", "בראשו", "ורובו", "גבי", "פרה", "מי", "סגי", "לה", "בראשה", "ורובה", "או", "לא"]
def paragraph11 : List String := ["היכא", "דנקיט", "מנא", "ונקיט", "לה", "לא", "תיבעי", "לך", "דסגי", "לה", "בראשה", "ורובה", "אלא", "כי", "תיבעי", "לך", "דנקיט", "מנא", "ולא", "נקיט", "לה", "מאי"]
def paragraph12 : List String := ["אמר", "ליה", "תניתוה", "ובלבד", "שתהא", "פרה", "ראשה", "ורובה", "מבפנים", "ושותה", "מאי", "לאו", "דנקיט", "מנא", "ולא", "נקיט", "לה", "לא", "דנקיט", "מנא", "ונקיט", "לה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev broad (inside holdsBucket : Bool) := inside && holdsBucket
abbrev narrow (inside holdsBucket holdsCow : Bool) := broad inside holdsBucket && holdsCow

theorem textualCase (i : Bool) :
    ((words.drop 20).take 11 = ["דנקיט", "מנא", "ונקיט", "לה", "לא", "תיבעי", "לך", "דסגי", "לה", "בראשה", "ורובה"]) ∧
    (narrow i true true = broad i true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i c : Bool) :
    ((words.drop 51).take 7 = ["מאי", "לאו", "דנקיט", "מנא", "ולא", "נקיט", "לה"] ∧
     (words.drop 58).take 5 = ["לא", "דנקיט", "מנא", "ונקיט", "לה"]) ∧
    (broad i true ≠ narrow i true c ↔ i = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.HoldingTheBucketAndTheCow
