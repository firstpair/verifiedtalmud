import VerifiedTalmud.Catalog
/-! 78b:13–14. Assume payment was thrown as instructed. The second version additionally tests whether the result qualifies under the borrowed procedure. Under the borrowed procedure the rejected defense would matter precisely when delivery otherwise qualifies. -/
namespace Talmud.AStipulationBorrowedFromDivorceDelivery
open Catalog

def paragraph13 : List String := ["הכא", "במאי", "עסקינן", "דאמר", "ליה", "זרוק", "לי", "חובי", "ותיפטר", "אי", "הכי", "מאי", "למימרא", "לא", "צריכא", "דאמר", "ליה", "זרוק", "לי", "חובי", "בתורת", "גיטין"]
def paragraph14 : List String := ["ואכתי", "מאי", "למימרא", "מהו", "דתימא", "מצי", "אמר", "ליה", "משטה", "אני", "בך", "קמ\"ל"]

def words : List String := paragraph13 ++ paragraph14
abbrev discharge171 (unconditional qualifies teasingAccepted : Bool) := unconditional || (qualifies && !teasingAccepted)

theorem textualCase (q : Bool) :
    ((words.drop 5).take 4 = ["זרוק", "לי", "חובי", "ותיפטר"] ∧
     (words.drop 17).take 5 = ["זרוק", "לי", "חובי", "בתורת", "גיטין"]) ∧
    (discharge171 true q false ≠ discharge171 false q false ↔ q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (q : Bool) :
    ((words.drop 27).take 7 = ["מצי", "אמר", "ליה", "משטה", "אני", "בך", "קמ\"ל"]) ∧
    (discharge171 false q true ≠ discharge171 false q false ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.AStipulationBorrowedFromDivorceDelivery
