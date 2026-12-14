import VerifiedTalmud.Catalog
/-! 148b:4–5. If he dies all acquire; if he recovers he retracts every gift. The flags mark recovery, division and the last gift. On recovery only the last gift is retracted. -/
namespace Talmud.DeathbedGiftsDividedOrReconsidered
open Catalog

def paragraph4 : List String := ["אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "שכיב", "מרע", "שכתב", "כל", "נכסיו", "לאחרים", "רואין", "אם", "במחלק", "מת", "קנו", "כולן", "עמד", "חוזר", "בכולן"]
def paragraph5 : List String := ["אם", "בנמלך", "מת", "קנו", "כולן", "עמד", "אינו", "חוזר", "אלא", "באחרון", "ודלמא", "עיוני", "קא", "מעיין", "והדר", "יהיב", "סתמיה", "דשכיב", "מרע", "מידק", "דייק", "והדר", "יהיב"]

def words : List String := paragraph4 ++ paragraph5
abbrev retracts (recovered dividing isLast : Bool) := recovered && (dividing || isLast)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 1).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (l d : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 14).take 9 = ["רואין", "אם", "במחלק", "מת", "קנו", "כולן", "עמד", "חוזר", "בכולן"]) ∧
    (retracts true true l = true ∧ retracts false d l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 28).take 5 = ["עמד", "אינו", "חוזר", "אלא", "באחרון"]) ∧
    (retracts true false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DeathbedGiftsDividedOrReconsidered
