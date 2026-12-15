import VerifiedTalmud.Catalog
/-! 70a:6–7. Separate the nonparticipant from the recipient and all the recipient’s partners. Count one or more partners. The implication of the singular wording is under discussion. -/
namespace Talmud.TheUnmentionedEiruvPartner
open Catalog

def paragraph6 : List String := ["קתני", "מיהת", "רישא", "אחד", "שלא", "עירב", "נותן", "רשותו", "לאחד", "שעירב", "ה\"ד", "אי", "דליכא", "אחרינא", "בהדיה", "בהדי", "מאן", "עירב"]
def paragraph7 : List String := ["אלא", "פשיטא", "דאיכא", "אחרינא", "בהדיה", "וקתני", "לאחד", "שעירב"]

def words : List String := paragraph6 ++ paragraph7
abbrev participants (other : Nat) := 1 + other
abbrev residents (other : Nat) := 1 + participants other

theorem textualCase (n : Nat) :
    ((words.drop 3).take 7 = ["אחד", "שלא", "עירב", "נותן", "רשותו", "לאחד", "שעירב"] ∧
     (words.drop 11).take 7 = ["אי", "דליכא", "אחרינא", "בהדיה", "בהדי", "מאן", "עירב"]) ∧
    (residents n = 2 → participants n < 2) := by
  refine ⟨by decide, ?_⟩
  unfold residents participants; omega

theorem consequence (n : Nat) :
    ((words.drop 18).take 8 = ["אלא", "פשיטא", "דאיכא", "אחרינא", "בהדיה", "וקתני", "לאחד", "שעירב"]) ∧
    (0 < n → 3 ≤ residents n ∧ 0 < participants n - 1) := by
  refine ⟨by decide, ?_⟩
  unfold residents participants; omega

end Talmud.TheUnmentionedEiruvPartner
