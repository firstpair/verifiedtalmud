import VerifiedTalmud.Catalog
/-! 79b:8–9. The flag says whether one already renounced. Likewise. -/
namespace Talmud.NoRenouncingTwice
open Catalog

def paragraph8 : List String := ["הוא", "אסור", "וחבירו", "מותר:", "פשיטא", "לא", "צריכא", "דהדר", "אידך", "ובטיל", "ליה", "לחבריה", "והא", "קמ\"ל", "דאין", "מבטלין", "וחוזרין", "ומבטלין:"]
def paragraph9 : List String := ["וכן", "אתה", "אומר", "בגוב", "של", "תבן", "שבין", "שני", "תחומי", "שבת:", "פשיטא", "לא", "צריכא", "לרע\"ק", "דאמר", "תחומין", "דאורייתא", "מהו", "דתימא", "ליגזור", "דלמא", "אתי", "לאיחלופי", "קמ\"ל:"]

def words : List String := paragraph8 ++ paragraph9
abbrev renounceAgain3223 (alreadyRenounced : Bool) : Bool := !alreadyRenounced

theorem textualCase  :
    ((words.drop 12).take 6 = ["והא", "קמ\"ל", "דאין", "מבטלין", "וחוזרין", "ומבטלין:"]) ∧
    (renounceAgain3223 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 10 = ["וכן", "אתה", "אומר", "בגוב", "של", "תבן", "שבין", "שני", "תחומי", "שבת:"]) ∧
    (renounceAgain3223 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoRenouncingTwice
