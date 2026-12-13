import VerifiedTalmud.Catalog
import VerifiedTalmud.RavaAndTheMirroredListsOfDistinctions
/-! 38a:2–3. The first contrast ends one word earlier here. Matching at offsets nine and ten gives a common block of twenty-one words. The words directly outside both ends differ. Compare the complete five-word clauses in both copies. Both are preserved in order and their lead verbs differ from one another. -/
namespace Talmud.RavaAndTheOffsetInTheTwoLists
open Catalog

def paragraph2 : List String := ["א\"ל", "רבא", "הא", "מדתנא", "דבי", "חזקיה", "נפקא", "דתנא", "דבי", "חזקיה", "מכה", "אדם", "ומכה", "בהמה"]
def paragraph3 : List String := ["מה", "מכה", "בהמה", "לא", "חלקת", "בו", "בין", "שוגג", "למזיד", "בין", "מתכוין", "לשאין", "מתכוין", "בין", "דרך", "ירידה", "לדרך", "עלייה", "לפוטרו", "ממון", "אלא", "לחייבו", "ממון", "אף", "מכה", "אדם", "לא", "תחלוק", "בו", "בין", "שוגג", "למזיד", "בין", "מתכוין", "לשאין", "מתכוין", "בין", "דרך", "ירידה", "לדרך", "עליה", "לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]

def words : List String := paragraph2 ++ paragraph3
def hereList := paragraph3
def other := RavaAndTheMirroredListsOfDistinctions.paragraph3

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 14).take 3 = ["מה", "מכה", "בהמה"] ∧
     (words.drop 20).take 3 = ["בין", "שוגג", "למזיד"] ∧
     (words.drop 23).take 4 = ["בין", "מתכוין", "לשאין", "מתכוין"] ∧
     (words.drop 32).take 2 = ["לפוטרו", "ממון"]) ∧
    ((hereList.drop 9).take 21 = (other.drop 10).take 21 ∧ hereList[8]? ≠ other[9]? ∧ hereList[30]? ≠ other[31]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 32).take 5 = ["לפוטרו", "ממון", "אלא", "לחייבו", "ממון"] ∧
     (words.drop 55).take 5 = ["לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]) ∧
    ((hereList.drop 17).take 5 = (other.drop 18).take 5 ∧ (hereList.reverse.take 5) = (other.reverse.take 5) ∧ hereList[17]? ≠ hereList.reverse[4]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAndTheOffsetInTheTwoLists
