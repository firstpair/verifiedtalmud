import VerifiedTalmud.Catalog
/-! 15b:2–3. Two stands for burning, one for suspense, zero for no ruling. For hands the decree was burning from the start; other items began in suspense. Yosei ben Yo’ezer and Yosei ben Yoḥanan put teruma touching a clod in suspense and ruled nothing on the air; the Sages of eighty years later made the clod a matter of burning and the air of suspense. -/
namespace Talmud.ClodAndAirDecreeInStages
open Catalog

def paragraph2 : List String := ["למימרא", "דחדא", "גזירתא", "הוה", "לשריפה", "והאמר", "אילפא", "ידים", "תחלת", "גזירתן", "לשריפה", "ידים", "הוא", "דתחלת", "גזירתן", "לשריפה", "הא", "מידי", "אחרינא", "לא"]
def paragraph3 : List String := ["אלא", "אתו", "אינהו", "גזור", "אגושא", "לתלות", "ואאוירא", "ולא", "כלום", "ואתו", "רבנן", "דפ'", "שנה", "גזור", "אגושא", "לשרוף", "ואאוירא", "לתלות"]

def words : List String := paragraph2 ++ paragraph3
abbrev firstDecree (hands : Bool) (otherItems : Nat) : Nat := if hands then 2 else otherItems
abbrev ruling (later clod : Bool) : Nat := (if clod then 1 else 0) + (if later then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((words.drop 6).take 1 = ["אילפא"]) else
  false

theorem textualCase  :
    (inPassage «ilfa» = true ∧
     (words.drop 7).take 4 = ["ידים", "תחלת", "גזירתן", "לשריפה"]) ∧
    (firstDecree true 1 = 2 ∧ firstDecree false 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ilfa» = true ∧
     (words.drop 23).take 6 = ["גזור", "אגושא", "לתלות", "ואאוירא", "ולא", "כלום"]) ∧
    (ruling false true = 1 ∧ ruling false false = 0 ∧ ruling true true = 2 ∧ ruling true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClodAndAirDecreeInStages
