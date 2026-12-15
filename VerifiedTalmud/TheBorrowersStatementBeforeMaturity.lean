import VerifiedTalmud.Catalog
/-! 66b:4–5. The initial reading treats the borrower’s statement as sufficient before maturity and allows embarrassment to explain it afterward. Remove the tentative early exception. Consider the verbal statement alone without any independent act of acquisition. -/
namespace Talmud.TheBorrowersStatementBeforeMaturity
open Catalog

def paragraph4 : List String := ["דלמא", "הכי", "קאמריתו", "אשכחיה", "בגו", "זמניה", "וא\"ל", "קני", "קני", "בתר", "זמניה", "ואמר", "ליה", "קני", "לא", "קני", "מאי", "טעמא", "מחמת", "כיסופא", "הוא", "דקאמר", "ליה"]
def paragraph5 : List String := ["ולא", "היא", "דאפילו", "בגו", "זמניה", "נמי", "לא", "קני", "והאי", "דקאמר", "ליה", "קני", "קא", "סבר", "כי", "מטי", "זמניה", "לא", "ליתי", "ליטרדן"]

def words : List String := paragraph4 ++ paragraph5
abbrev suggested (before stated : Bool) := before && stated
abbrev sufficientByItself (before stated : Bool) := suggested before stated && !before

theorem textualCase (b : Bool) :
    ((words.drop 3).take 6 = ["אשכחיה", "בגו", "זמניה", "וא\"ל", "קני", "קני"] ∧
     (words.drop 9).take 7 = ["בתר", "זמניה", "ואמר", "ליה", "קני", "לא", "קני"]) ∧
    (suggested b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b s : Bool) :
    ((words.drop 23).take 8 = ["ולא", "היא", "דאפילו", "בגו", "זמניה", "נמי", "לא", "קני"] ∧
     (words.drop 37).take 6 = ["כי", "מטי", "זמניה", "לא", "ליתי", "ליטרדן"]) ∧
    (suggested b s ≠ sufficientByItself b s ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.TheBorrowersStatementBeforeMaturity
