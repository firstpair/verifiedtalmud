import VerifiedTalmud.Catalog
/-! 10b:9–12. Must one fetch a ladder to take down leavened bread lying on a beam before Passover? The first flag is that removal needs bodily effort; the second that it costs money. The model follows one side of the final, unresolved dilemma. Perhaps the Rabbis burdened him with bodily effort but not with paying a snake charmer; the question stays unresolved (teiku). -/
namespace Talmud.BreadOnABeamOrInASnakesMouth
open Catalog

def paragraph9 : List String := ["בעי", "רבא", "ככר", "בשמי", "קורה", "צריך", "סולם", "להורידה", "או", "אין", "צריך", "מי", "אמרינן", "כולי", "האי", "לא", "אטרחוהו", "רבנן", "כיון", "דלא", "נחית", "מנפשיה", "לא", "אתי", "למיכלה", "או", "דילמא", "זימנין", "דנפל", "ואתי", "למיכלה"]
def paragraph10 : List String := ["ואם", "תמצי", "לומר", "זימנין", "דנפל", "ואתי", "למיכלה", "ככר", "בבור", "צריך", "סולם", "להעלותה", "או", "אין", "צריך", "הכא", "ודאי", "דלא", "עבידא", "דסלקה", "מנפשה", "או", "דילמא", "זימנין", "דנחית", "למעבד", "צורכיה", "ואתי", "למיכליה"]
def paragraph11 : List String := ["את\"ל", "זימנין", "דנחית", "לצורכיה", "ואתי", "למיכלה", "ככר", "בפי", "נחש", "צריך", "חבר", "להוציא", "או", "אין", "צריך"]
def paragraph12 : List String := ["בגופיה", "אטרחוהו", "רבנן", "בממוניה", "לא", "אטרחוהו", "רבנן", "או", "דילמא", "לא", "שנא", "תיקו:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev searchBurden (bodilyEffort costsMoney : Bool) := bodilyEffort && !costsMoney

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 9 = ["ככר", "בשמי", "קורה", "צריך", "סולם", "להורידה", "או", "אין", "צריך"]) ∧
    (searchBurden true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 75).take 7 = ["בגופיה", "אטרחוהו", "רבנן", "בממוניה", "לא", "אטרחוהו", "רבנן"]) ∧
    (searchBurden b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BreadOnABeamOrInASnakesMouth
