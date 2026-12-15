import VerifiedTalmud.Catalog
/-! 57a:2–5. Treat loosening for immersion and sewing ornaments into the covering as independent conditions. Record permission and unwitting liability in that order. Leave sewn ornaments outside this clause. -/
namespace Talmud.HeadTiesAndUnwittingDeparture
open Catalog

def paragraph2 : List String := ["לא", "תצא", "אשה", "לא", "בחוטי", "צמר", "ולא", "בחוטי", "פשתן", "ולא", "ברצועות", "שבראשה", "ולא", "תטבול", "בהן", "עד", "שתרפם"]
def paragraph3 : List String := ["ולא", "בטוטפת", "ולא", "בסרביטין", "בזמן", "שאינן", "תפורים", "ולא", "בכבול", "לרה\"ר"]
def paragraph4 : List String := ["ולא", "בעיר", "של", "זהב", "ולא", "בקטלא", "ולא", "בנזמים", "ולא", "בטבעת", "שאין", "עליה", "חותם", "ולא", "במחט", "שאינה", "נקובה"]
def paragraph5 : List String := ["ואם", "יצאת", "אינה", "חייבת", "חטאת:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev immersionObstacle (loose : Bool) := !loose
abbrev listed (sewn : Bool) := !sewn
abbrev outcome (covered : Bool) : Option (Bool × Bool) := if covered then some (false, false) else none

theorem textualCase (l s : Bool) :
    ((words.drop 12).take 5 = ["ולא", "תטבול", "בהן", "עד", "שתרפם"] ∧
     (words.drop 21).take 3 = ["בזמן", "שאינן", "תפורים"]) ∧
    (immersionObstacle l = false ∧ listed s = true ↔ l = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 17).take 7 = ["ולא", "בטוטפת", "ולא", "בסרביטין", "בזמן", "שאינן", "תפורים"] ∧
     (words.drop 44).take 5 = ["ואם", "יצאת", "אינה", "חייבת", "חטאת:"]) ∧
    (outcome (listed s) = some (false, false) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HeadTiesAndUnwittingDeparture
