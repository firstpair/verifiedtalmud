import VerifiedTalmud.Catalog
/-! 7a:1–3. Fix consent and the other requirements in the described cases. The guarantor analogy allows the woman not to receive, and the emancipation analogy allows the intended husband not to pay. Payment goes from a third party to the intended husband. Neither direct payment by him nor receipt by her occurs. -/
namespace Talmud.CombiningTheTwoThirdPartyAnalogies
open Catalog

def paragraph1 : List String := ["ואקדש", "לך", "מקודשת", "מדין", "ערב", "ערב", "לאו", "אף", "ע\"ג", "דלא", "מטי", "הנאה", "לידיה", "קא", "משעביד", "נפשיה", "האי", "איתתא", "נמי", "אע\"ג", "דלא", "מטי", "הנאה", "לידה", "קא", "משעבדא", "ומקניא", "נפשה"]
def paragraph2 : List String := ["הילך", "מנה", "והתקדשי", "לפלוני", "מקודשת", "מדין", "עבד", "כנעני", "עבד", "כנעני", "לאו", "אף", "ע\"ג", "דלא", "קא", "חסר", "ולא", "מידי", "קא", "קני", "נפשיה", "האי", "גברא", "נמי", "אע\"ג", "דלא", "קא", "חסר", "ולא", "מידי", "קא", "קני", "לה", "להאי", "איתתא"]
def paragraph3 : List String := ["תן", "מנה", "לפלוני", "ואקדש", "אני", "לו", "מקודשת", "מדין", "שניהם", "ערב", "לאו", "אף", "ע\"ג", "דלא", "קא", "מטי", "הנאה", "לידיה", "קא", "משעבד", "נפשיה", "האי", "איתתא", "נמי", "אע\"ג", "דלא", "קא", "מטי", "הנאה", "לידה", "קא", "מקניא", "נפשה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev works (guarantor emancipation receives pays : Bool) := (receives || guarantor) && (pays || emancipation)

theorem textualCase (g e : Bool) :
    ((words.drop 2).take 3 = ["מקודשת", "מדין", "ערב"] ∧
     (words.drop 32).take 4 = ["מקודשת", "מדין", "עבד", "כנעני"]) ∧
    (works g e false true = g ∧ works g e true false = e) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (g e : Bool) :
    ((words.drop 63).take 9 = ["תן", "מנה", "לפלוני", "ואקדש", "אני", "לו", "מקודשת", "מדין", "שניהם"]) ∧
    (works g e false false = true ↔ g = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

end Talmud.CombiningTheTwoThirdPartyAnalogies
