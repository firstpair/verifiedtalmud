import VerifiedTalmud.Catalog
/-! 66a:5–6. Represent the particular concern of mistaken offering. The alternative concern about ordinary use is left aside. The reply assigns both future eligibility and preoccupation to the reserved animals and neither to those left to graze. -/
namespace Talmud.WhyTheGrazingComparisonFails
open Catalog

def paragraph5 : List String := ["תקלה", "דמאי", "אי", "תקלה", "דהקרבה", "אפילו", "כל", "רעיות", "נמי", "אי", "תקלה", "דגיזה", "ועבודה", "אפילו", "כל", "רעיות", "נמי"]
def paragraph6 : List String := ["לעולם", "תקלה", "דהקרבה", "והנך", "דלאו", "בני", "הקרבה", "נינהו", "לא", "טריד", "בהו", "הך", "דבת", "הקרבה", "היא", "טריד", "בה"]

def words : List String := paragraph5 ++ paragraph6
abbrev risk (eligible preoccupied : Bool) := eligible && preoccupied

theorem textualCase (p : Bool) :
    ((words.drop 2).take 7 = ["אי", "תקלה", "דהקרבה", "אפילו", "כל", "רעיות", "נמי"]) ∧
    (risk false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 21).take 7 = ["דלאו", "בני", "הקרבה", "נינהו", "לא", "טריד", "בהו"] ∧
     (words.drop 28).take 6 = ["הך", "דבת", "הקרבה", "היא", "טריד", "בה"]) ∧
    (risk true true = true ∧ risk false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyTheGrazingComparisonFails
