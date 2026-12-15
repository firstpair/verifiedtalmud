import VerifiedTalmud.Catalog
/-! 115a:4–8. Take one son and one daughter. Rabbi Zekharya’s equality conflicts with exclusive priority for the son. Number the listed branches in order. Compare a descendant with the next branch and with that descendant’s own ancestor. No ranking of cousins within a generation is assumed. -/
namespace Talmud.DescendantBranchesBeforeCollateralKin
open Catalog

def paragraph4 : List String := ["ואי", "סלקא", "דעתך", "מתני'", "רבי", "זכריה", "בן", "הקצב", "היא", "הא", "אמר", "אחד", "הבן", "ואחד", "הבת", "שוין", "בנכסי", "האם"]
def paragraph5 : List String := ["ותנא", "דידן", "ממ\"נ", "אי", "דריש", "מטות", "אשה", "נמי", "תירש", "את", "בנה", "אי", "לא", "דריש", "מטות", "בן", "דקודם", "לבת", "בנכסי", "האם", "מנא", "ליה"]
def paragraph6 : List String := ["לעולם", "דריש", "מטות", "ושאני", "הכא", "דאמר", "קרא", "(במדבר", "לו,", "ח)", "וכל", "בת", "יורשת", "נחלה", "יורשת", "ואינה", "מורשת:"]
def paragraph7 : List String := ["מתני׳", "סדר", "נחלות", "כך", "הוא", "(במדבר", "כז,", "ח)", "איש", "כי", "ימות", "ובן", "אין", "לו", "והעברתם", "את", "נחלתו", "לבתו", "בן", "קודם", "לבת", "כל", "יוצאי", "יריכו", "של", "בן", "קודמין", "לבת", "בת", "קודמת", "לאחין", "יוצאי", "יריכה", "של", "בת", "קודמין", "לאחין", "אחין", "קודמין", "לאחי", "האב", "יוצאי", "יריכן", "של", "אחין", "קודמין", "לאחי", "האב"]
def paragraph8 : List String := ["זה", "הכלל", "כל", "הקודם", "בנחלה", "יוצאי", "יריכו", "קודמין", "והאב", "קודם", "לכל", "יוצאי", "יריכו:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev sonFirst (equalShares : Bool) := !equalShares
abbrev rank (branch generation : Nat) := (branch,generation)
abbrev precedes (a b : Nat × Nat) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zechariah-b-hakatzav» then decide ((words.drop 4).take 4 = ["רבי", "זכריה", "בן", "הקצב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     (words.drop 11).take 7 = ["אחד", "הבן", "ואחד", "הבת", "שוין", "בנכסי", "האם"] ∧
     (words.drop 33).take 5 = ["בן", "דקודם", "לבת", "בנכסי", "האם"]) ∧
    (sonFirst true = false ∧ sonFirst false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b g : Nat) :
    (inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     (words.drop 78).take 7 = ["כל", "יוצאי", "יריכו", "של", "בן", "קודמין", "לבת"] ∧
     (words.drop 105).take 13 = ["זה", "הכלל", "כל", "הקודם", "בנחלה", "יוצאי", "יריכו", "קודמין", "והאב", "קודם", "לכל", "יוצאי", "יריכו:"]) ∧
    (precedes (rank b (g+1)) (rank (b+1) 0) ∧ precedes (rank b 0) (rank b (g+1))) := by
  refine ⟨by decide, ?_⟩
  simp [precedes]

end Talmud.DescendantBranchesBeforeCollateralKin
