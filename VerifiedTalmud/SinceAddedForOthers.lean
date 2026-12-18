import VerifiedTalmud.Catalog
/-! 14b:2–3. The flag says whether it was added for others. Likewise. -/
namespace Talmud.SinceAddedForOthers
open Catalog

def paragraph2 : List String := ["כגון", "שבא", "על", "אמו", "והוליד", "בת", "דאיסור", "בתו", "ואחותו", "בהדי", "הדדי", "אתי", "נשאת", "לאחיו", "מיגו", "דאיתוסף", "איסור", "לגבי", "אחין", "איתוסף", "איסורא", "לגבי", "דידיה"]
def paragraph3 : List String := ["נשאת", "לאחי", "אביו", "מיגו", "דאיתוסף", "איסורא", "לגבי", "שאר", "אחי", "אביו", "איתוסף", "לגבי", "דידיה", "ה\"ל", "אשת", "איש", "מיגו", "דאיתוסף", "איסור", "לגבי", "עלמא", "איתוסף", "נמי", "לגבי", "דידיה", "ה\"ל", "נדה", "מיגו", "דאיתוסף", "איסור", "לגבי", "בעלה", "איתוסף", "נמי", "לגבי", "דידיה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev added3249 (forOthers : Bool) : Bool := forOthers

theorem textualCase  :
    ((words.drop 14).take 9 = ["מיגו", "דאיתוסף", "איסור", "לגבי", "אחין", "איתוסף", "איסורא", "לגבי", "דידיה"]) ∧
    (added3249 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 48).take 11 = ["ה\"ל", "נדה", "מיגו", "דאיתוסף", "איסור", "לגבי", "בעלה", "איתוסף", "נמי", "לגבי", "דידיה:"]) ∧
    (added3249 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinceAddedForOthers
