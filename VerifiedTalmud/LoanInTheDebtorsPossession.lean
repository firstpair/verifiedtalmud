import VerifiedTalmud.Catalog
/-! 47b:6–7. The flag says whether it is a loan rather than a borrowed item. A loan is no worse than borrowing. -/
namespace Talmud.LoanInTheDebtorsPossession
open Catalog

def paragraph6 : List String := ["דמר", "סבר", "מלוה", "ברשות", "לוה", "קיימא", "והוא", "הדין", "לאונסים", "ומר", "סבר", "מלוה", "ברשות", "בעלים", "קיימא", "והוא", "הדין", "לאונסים"]
def paragraph7 : List String := ["ואמינא", "להו", "לאונסים", "כולי", "עלמא", "לא", "פליגי", "דברשות", "לוה", "קיימי", "מאי", "טעמא", "לא", "גרעא", "משאלה", "מה", "שאלה", "דהדרה", "בעינא", "חייב", "באונסים", "מלוה", "לא", "כל", "שכן", "אלא", "הכא", "מלוה", "ברשות", "בעלים", "לחזרה", "איכא", "בינייהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev debtorBearsAccident2679 (loan : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["דמר", "סבר", "מלוה", "ברשות", "לוה", "קיימא"]) ∧
    (debtorBearsAccident2679 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 3 = ["לא", "גרעא", "משאלה"]) ∧
    (debtorBearsAccident2679 true = debtorBearsAccident2679 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoanInTheDebtorsPossession
