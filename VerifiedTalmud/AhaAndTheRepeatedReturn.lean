import VerifiedTalmud.Catalog
/-! 87a:10–11. Compare an initial action with a rule renewing the duty each time the original condition returns. The totals coincide only when there is no recurrence. Count the first return as one action. Ninety-nine more occasions suffice and are necessary to reach at least a hundred returns. The example is not an upper limit. -/
namespace Talmud.AhaAndTheRepeatedReturn
open Catalog

def paragraph10 : List String := ["כסהו", "ונתגלה:", "אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "מאי", "שנא", "מהשבת", "אבדה", "דאמר", "מר", "(דברים", "כב,", "א)", "השב", "אפילו", "מאה", "פעמים"]
def paragraph11 : List String := ["אמר", "ליה", "התם", "לא", "כתיב", "מיעוטא", "הכא", "כתיב", "מיעוטא", "וכסהו:"]

def words : List String := paragraph10 ++ paragraph11
def acts (recurs : Nat) (repeatable : Bool) := if repeatable then recurs+1 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 4).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 2 = ["כסהו", "ונתגלה:"] ∧
     (words.drop 10).take 4 = ["מאי", "שנא", "מהשבת", "אבדה"] ∧
     (words.drop 25).take 8 = ["התם", "לא", "כתיב", "מיעוטא", "הכא", "כתיב", "מיעוטא", "וכסהו:"]) ∧
    (acts n true = acts n false ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [acts]

theorem consequence (n : Nat) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 4 = ["השב", "אפילו", "מאה", "פעמים"] ∧
     (words.drop 29).take 4 = ["הכא", "כתיב", "מיעוטא", "וכסהו:"]) ∧
    (100 ≤ acts n true ↔ 99 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [acts]

end Talmud.AhaAndTheRepeatedReturn
