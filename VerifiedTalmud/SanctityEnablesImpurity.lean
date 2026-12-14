import VerifiedTalmud.Catalog
/-! 102b:6–7. The first flag marks an item treated as already burned. The second marks the regard for sanctity given in the reply. This models the question put to Rav Ashi. It is not a ruling. -/
namespace Talmud.SanctityEnablesImpurity
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "רב", "אשי", "לרב", "כהנא", "מדאמר", "רבי", "שמעון", "כל", "העומד", "לזרוק", "כזרוק", "דמי", "כל", "העומד", "לשרוף", "נמי", "כשרוף", "דמי", "נותר", "ופרה", "אמאי", "מטמאין", "טומאת", "אוכלין", "עפרא", "בעלמא", "נינהו", "אמר", "ליה", "חיבת", "הקודש", "מכשרתן"]
def paragraph7 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "נהי", "דמהניא", "להו", "חיבת", "הקודש", "לאיפסולי", "דגופיה", "ליקרויי", "טמא", "נמי", "למימני", "ביה", "ראשון", "ושני"]

def words : List String := paragraph6 ++ paragraph7
abbrev foodImpure (asDust sanctity : Bool) := !asDust || sanctity
abbrev countsDegrees (disqualifiesItself calledImpure : Bool) := disqualifiesItself && calledImpure

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רב", "אשי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 3 = ["חיבת", "הקודש", "מכשרתן"]) ∧
    (foodImpure true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 4 = ["למימני", "ביה", "ראשון", "ושני"]) ∧
    (countsDegrees true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SanctityEnablesImpurity
