import VerifiedTalmud.Catalog
/-! 85a:15–16. One would not offer them with their dung: “present it to your governor”. The flags mark a disqualified offering and the chance that it is offered. Lest another priest who does not know offer them; without that concern there would be no need. -/
namespace Talmud.RinsingTheInnardsOfAnUnfitOffering
open Catalog

def paragraph15 : List String := ["היכי", "נעביד", "נקרבינהו", "בפרתייהו", "(מלאכי", "א,", "ח)", "הקריבהו", "נא", "לפחתך", "הירצך", "או", "הישא", "פניך"]
def paragraph16 : List String := ["אנן", "הכי", "קאמרינן", "מדיחן", "למה", "לי", "דאי", "מיתרמי", "כהן", "אחרינא", "ולא", "ידע", "נסקינהו"]

def words : List String := paragraph15 ++ paragraph16
abbrev rinse (disqualified mightBeOffered : Bool) : Bool := !disqualified || mightBeOffered

theorem textualCase (m : Bool) :
    ((words.drop 7).take 3 = ["הקריבהו", "נא", "לפחתך"]) ∧
    (rinse false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (k : Bool) :
    ((words.drop 24).take 3 = ["ולא", "ידע", "נסקינהו"]) ∧
    (rinse true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RinsingTheInnardsOfAnUnfitOffering
