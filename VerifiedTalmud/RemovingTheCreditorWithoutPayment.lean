import VerifiedTalmud.Catalog
/-! 67a:15–16. Model the proposed offset that Rav Ashi rejects. It would extinguish the whole positive debt without new payment. Measure the implicit recovery as the difference between the original balance and the proposed reduced balance. This explains the comparison to judicial recovery. -/
namespace Talmud.RemovingTheCreditorWithoutPayment
open Catalog

def paragraph15 : List String := ["אמר", "רב", "אשי", "השתא", "דאמרת", "אכל", "טפי", "לא", "מפקינן", "מיניה", "אכל", "שיעור", "זוזי", "נמי", "לא", "מסלקינן", "ליה", "בלא", "זוזי", "מאי", "טעמא", "סלוקי", "בלא", "זוזי", "אפוקי", "מיניה", "הוא", "הוי", "אבק", "רבית", "ואבק", "רבית", "אינה", "יוצאה", "בדיינין"]
def paragraph16 : List String := ["עבד", "רב", "אשי", "עובדא", "ביתומים", "קטנים"]

def words : List String := paragraph15 ++ paragraph16
abbrev credited (loan fruit : Nat) := min loan fruit
abbrev unpaid (loan fruit : Nat) := loan - credited loan fruit

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (d f : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 5 = ["אכל", "טפי", "לא", "מפקינן", "מיניה"] ∧
     (words.drop 10).take 9 = ["אכל", "שיעור", "זוזי", "נמי", "לא", "מסלקינן", "ליה", "בלא", "זוזי"]) ∧
    (0 < d → d ≤ f → unpaid d f = 0 ∧ credited d f > 0) := by
  refine ⟨by decide, ?_⟩
  unfold unpaid credited; omega

theorem consequence (d f : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 21).take 6 = ["סלוקי", "בלא", "זוזי", "אפוקי", "מיניה", "הוא"] ∧
     (words.drop 30).take 5 = ["ואבק", "רבית", "אינה", "יוצאה", "בדיינין"]) ∧
    (d - unpaid d f = credited d f) := by
  refine ⟨by decide, ?_⟩
  unfold unpaid credited; omega

end Talmud.RemovingTheCreditorWithoutPayment
