import VerifiedTalmud.Catalog
/-! 43a:4–5. The first flag says the Sages disagree even about a moving boat, the second that the boat is moving. If there is no dispute about a moving boat, their stringency there is voluntary. Then their view would be a prohibition, not a wish to be stringent. -/
namespace Talmud.StringencyOnAMovingBoat
open Catalog

def paragraph4 : List String := ["אי", "אמרת", "בשלמא", "במהלכת", "לא", "פליגי", "היינו", "דקתני", "רצו", "דילמא", "עמדה"]
def paragraph5 : List String := ["אלא", "אי", "אמרת", "פליגי", "האי", "רצו", "להחמיר", "איסורא", "הוא"]

def words : List String := paragraph4 ++ paragraph5
abbrev voluntary (disputeOnMoving moving : Bool) : Bool := moving && !disputeOnMoving

theorem textualCase  :
    ((words.drop 0).take 6 = ["אי", "אמרת", "בשלמא", "במהלכת", "לא", "פליגי"]) ∧
    (voluntary false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 15).take 5 = ["האי", "רצו", "להחמיר", "איסורא", "הוא"]) ∧
    (voluntary true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.StringencyOnAMovingBoat
