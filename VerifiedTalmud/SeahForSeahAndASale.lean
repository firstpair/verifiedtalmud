import VerifiedTalmud.Catalog
/-! 15a:14–15. First flag: the transaction is a loan; second: it is a se’a for a se’a. Such borrowing is forbidden as interest. The same flags. There it is a loan; here a sale, where buying cheap and selling dear is not interest. -/
namespace Talmud.SeahForSeahAndASale
open Catalog

def paragraph14 : List String := ["א\"ל", "אביי", "וכי", "מותר", "ללות", "סאה", "בסאה", "במקום", "שקנו", "מידו"]
def paragraph15 : List String := ["א\"ל", "התם", "הלואה", "והכא", "זביני:"]

def words : List String := paragraph14 ++ paragraph15
abbrev interestConcern (isLoan seahForSeah : Bool) : Bool := isLoan && seahForSeah

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["וכי", "מותר", "ללות", "סאה", "בסאה"]) ∧
    (interestConcern true true = true ∧ interestConcern false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 3 = ["התם", "הלואה", "והכא"]) ∧
    (interestConcern false true = false ∧ interestConcern l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SeahForSeahAndASale
