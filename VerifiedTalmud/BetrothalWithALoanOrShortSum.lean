import VerifiedTalmud.Catalog
/-! 47a:10–12. The first flag marks money lent to be spent, the second that the lender still owns it. A loan is given to be spent, so it is no longer his to give. A maneh is one hundred dinars; one dinar short leaves ninety-nine. The dispute is whether she is embarrassed to claim the missing dinar. -/
namespace Talmud.BetrothalWithALoanOrShortSum
open Catalog

def paragraph10 : List String := ["אמר", "רב", "המקדש", "במלוה", "אינה", "מקודשת", "מלוה", "להוצאה", "ניתנה", "נימא", "כתנאי", "המקדש", "במלוה", "אינה", "מקודשת", "ויש", "אומרים", "מקודשת", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "מלוה", "להוצאה", "ניתנה", "ומר", "סבר", "מלוה", "לאו", "להוצאה", "ניתנה"]
def paragraph11 : List String := ["ותסברא", "אימא", "סיפא", "ושוים", "במכר", "שזה", "קנה", "אי", "אמרת", "מלוה", "להוצאה", "ניתנה", "במאי", "קני"]
def paragraph12 : List String := ["אמר", "רב", "נחמן", "הונא", "חברין", "מוקים", "לה", "במילי", "אוחרי", "והכא", "במאי", "עסקינן", "כגון", "שאמר", "לה", "התקדשי", "לי", "במנה", "ונמצא", "מנה", "חסר", "דינר", "מר", "סבר", "כסיפא", "לה", "מילתא", "למיתבעיה", "ומר", "סבר", "לא", "כסיפא", "לה", "מילתא", "למיתבעיה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev betrothedLoan (givenToBeSpent lenderOwns : Bool) := !givenToBeSpent && lenderOwns
abbrev given (maneh missing : Nat) : Nat := maneh - missing

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "המקדש"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 47).take 4 = ["אמר", "רב", "נחמן", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 49).take 3 = ["נחמן", "הונא", "חברין"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 2).take 7 = ["המקדש", "במלוה", "אינה", "מקודשת", "מלוה", "להוצאה", "ניתנה"]) ∧
    (betrothedLoan true o = false ∧ betrothedLoan false true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (m d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 62).take 7 = ["התקדשי", "לי", "במנה", "ונמצא", "מנה", "חסר", "דינר"]) ∧
    (m = 100 → d = 1 → given m d = 99) := by
  refine ⟨by decide, ?_⟩
  unfold given
  omega

end Talmud.BetrothalWithALoanOrShortSum
