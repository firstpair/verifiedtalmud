import VerifiedTalmud.Catalog
/-! 100a:4–5. The flag says whether his duress is great. Lesser duress. -/
namespace Talmud.UncircumcisedSentTeruma
open Catalog

def paragraph4 : List String := ["וכולן", "משגרין", "להם", "לבתיהן", "חוץ", "מטמא", "ונושא", "אשה", "שאינה", "הוגנת", "לו", "אבל", "ערל", "משגרינן", "ליה", "מאי", "טעמא"]
def paragraph5 : List String := ["משום", "דאניס", "טמא", "נמי", "הא", "אניס", "האי", "נפיש", "אונסיה", "והאי", "לא", "נפיש", "אונסיה"]

def words : List String := paragraph4 ++ paragraph5
abbrev send3377 (greatDuress : Bool) : Bool := greatDuress

theorem textualCase  :
    ((words.drop 11).take 6 = ["אבל", "ערל", "משגרינן", "ליה", "מאי", "טעמא"]) ∧
    (send3377 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["האי", "נפיש", "אונסיה", "והאי", "לא", "נפיש", "אונסיה"]) ∧
    (send3377 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncircumcisedSentTeruma
