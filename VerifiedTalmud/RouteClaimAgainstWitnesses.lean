import VerifiedTalmud.Catalog
/-! 81b:4–5. The first flag selects Abaye’s view, the second records that the presence of water on that road is known as if by witnesses. Rava relies on the better claim the renter could have made. Abaye rejects the argument where it contradicts witnesses. -/
namespace Talmud.RouteClaimAgainstWitnesses
open Catalog

def paragraph4 : List String := ["ההוא", "גברא", "דאוגר", "ליה", "חמרא", "לחבריה", "אמר", "ליה", "חזי", "לא", "תיזול", "באורחא", "דנהר", "פקוד", "דאיכא", "מיא", "זיל", "באורחא", "דנרש", "דליכא", "מיא", "אזיל", "באורחא", "דנהר", "פקוד", "ומית", "חמרא", "כי", "אתא", "אמר", "אין", "באורחא", "דנהר", "פקוד", "אזלי", "ומיהו", "ליכא", "מיא"]
def paragraph5 : List String := ["א\"ל", "רבא", "מה", "ליה", "לשקר", "אי", "בעי", "אמר", "ליה", "אנא", "באורחא", "דנרש", "אזלי", "אמר", "ליה", "אביי", "מה", "לי", "לשקר", "במקום", "עדים", "לא", "אמרינן"]

def words : List String := paragraph4 ++ paragraph5
abbrev accepted (abaye witnesses : Bool) := !(abaye && witnesses)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 39).take 2 = ["רבא", "מה"]) else
  if p = «abaye» then decide ((words.drop 53).take 1 = ["אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 6 = ["אזיל", "באורחא", "דנהר", "פקוד", "ומית", "חמרא"] ∧
     (words.drop 40).take 3 = ["מה", "ליה", "לשקר"]) ∧
    (accepted false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 54).take 7 = ["מה", "לי", "לשקר", "במקום", "עדים", "לא", "אמרינן"]) ∧
    (accepted true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RouteClaimAgainstWitnesses
