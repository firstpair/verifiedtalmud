import VerifiedTalmud.Catalog
/-! 10a:6–7. The verse gives two, and one is added so the court is not evenly split. Add two for “they shall justify” and two for “they shall condemn” to the three already derived. -/
namespace Talmud.ThreeOrSevenJudges
open Catalog

def paragraph6 : List String := ["מכות", "בשלשה", "כו':", "מנהני", "מילי", "אמר", "רב", "הונא", "אמר", "קרא", "(דברים", "כה,", "א)", "ושפטום", "שנים", "ואין", "בית", "דין", "שקול", "מוסיפין", "עליהם", "עוד", "אחד", "הרי", "כאן", "שלשה"]
def paragraph7 : List String := ["אלא", "מעתה", "(דברים", "כה,", "א)", "והצדיקו", "שנים", "והרשיעו", "שנים", "הרי", "כאן", "שבעה", "ההוא", "מיבעי", "ליה", "כדעולא", "דאמר", "עולא", "רמז", "לעדים", "זוממין", "מן", "התורה", "מניין"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «ulla» then decide ((words.drop 42).take 2 = ["דאמר", "עולא"]) else
  false

theorem textualCase (two : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 19).take 7 = ["מוסיפין", "עליהם", "עוד", "אחד", "הרי", "כאן", "שלשה"]) ∧
    (two = 2 → two + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (base a b : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 35).take 3 = ["הרי", "כאן", "שבעה"]) ∧
    (base = 3 → a = 2 → b = 2 → base + a + b = 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeOrSevenJudges
