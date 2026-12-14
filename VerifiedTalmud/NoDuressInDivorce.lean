import VerifiedTalmud.Catalog
/-! 2b:5–6. The condition is that he does not return. The third flag would let duress excuse him. Months are counted from the giving of the bill; m is the month of his return. -/
namespace Talmud.NoDuressInDivorce
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "ולענין", "גיטין", "אינו", "כן", "אלמא", "קסבר", "רבא", "אין", "אונס", "בגיטין"]
def paragraph6 : List String := ["מנא", "ליה", "לרבא", "הא", "אילימא", "מהא", "דתנן", "הרי", "זה", "גיטיך", "אם", "לא", "באתי", "מכאן", "ועד", "שנים", "עשר", "חדש", "ומת", "בתוך", "שנים", "עשר", "חדש", "אינו", "גט", "מת", "הוא", "דאינו", "גט", "הא", "חלה", "הרי", "זה", "גט"]

def words : List String := paragraph5 ++ paragraph6
abbrev billTakesEffect (returned prevented duressCounts : Bool) := !returned && !(prevented && duressCounts)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "ולענין"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["אין", "אונס", "בגיטין"]) ∧
    (billTakesEffect false p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t m : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 8 = ["אם", "לא", "באתי", "מכאן", "ועד", "שנים", "עשר", "חדש"]) ∧
    (t = 12 → m < t → m + 1 ≤ 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NoDuressInDivorce
