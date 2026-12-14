import VerifiedTalmud.Catalog
/-! 56b:4–7. The first flag marks that a literal hand is possible, the second the Gemara’s conclusion; on the objection “his hand” means his possession, as with “all his land from his hand”. The objector, Rabba bar Memel (רבה בר ממל), has no catalog entry. Once concluded (second flag), “his hand” is the actual hand wherever that is possible; where it is not, as with land, it means his possession. -/
namespace Talmud.FromHisHandMeansHisHand
open Catalog

def paragraph4 : List String := ["מתקיף", "לה", "רבה", "בר", "ממל", "כל", "היכא", "דכתיב", "ידו", "ידו", "ממש", "הוא", "אלא", "מעתה", "דכתיב", "(במדבר", "כא,", "כו)", "ויקח", "את", "כל", "ארצו", "מידו", "הכי", "נמי", "דכל", "ארעא", "בידיה", "הוה", "נקיט", "לה", "אלא", "מרשותו", "הכא", "נמי", "מרשותו"]
def paragraph5 : List String := ["וכל", "היכא", "דכתיב", "ידו", "לאו", "ידו", "ממש", "הוא", "והתניא", "(שמות", "כב,", "ג)", "אם", "המצא", "תמצא", "בידו", "אין", "לי", "אלא", "ידו", "גגו", "חצירו", "וקרפיפו", "מנין", "ת\"ל", "אם", "המצא", "תמצא", "מ\"מ"]
def paragraph6 : List String := ["טעמא", "דכתב", "רחמנא", "אם", "המצא", "תמצא", "הא", "לאו", "הכי", "הוה", "אמינא", "כל", "היכא", "דכתב", "ידו", "ידו", "ממש", "הוא", "ותו", "תניא", "ונתן", "בידה", "אין", "לי", "אלא", "ידה", "גגה", "חצירה", "וקרפיפה", "מנין", "ת\"ל", "ונתן", "מ\"מ", "טעמא", "דכתב", "רחמנא", "ונתן", "הא", "לאו", "הכי", "הו\"א", "כל", "היכא", "דכתב", "ידו", "ידו", "ממש"]
def paragraph7 : List String := ["אלא", "כל", "ידו", "ידו", "ממש", "הוא", "ושאני", "התם", "דליכא", "למימר", "הכי", "אלא", "ברשותו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev meansActualHand (literalPossible concluded : Bool) := concluded && literalPossible

theorem textualCase (l : Bool) :
    ((words.drop 31).take 5 = ["אלא", "מרשותו", "הכא", "נמי", "מרשותו"]) ∧
    (meansActualHand l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 112).take 11 = ["אלא", "כל", "ידו", "ידו", "ממש", "הוא", "ושאני", "התם", "דליכא", "למימר", "הכי"]) ∧
    (meansActualHand l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FromHisHandMeansHisHand
