import VerifiedTalmud.Catalog
/-! 10b:18–19. Fix another opportunity before the prohibition and assume the prior search, if performed, was sufficient. Model the dispute at this stage of the discussion over the concern that the searcher might eat the leaven. -/
namespace Talmud.MissedSearchAndTheProhibitionBoundary
open Catalog

def paragraph18 : List String := ["אלא", "רבי", "יהודה", "נמי", "אם", "לא", "בדק", "קאמר"]
def paragraph19 : List String := ["והכא", "בהא", "קמיפלגי", "מר", "סבר", "מקמי", "איסורא", "אין", "בתר", "איסורא", "לא", "גזירה", "דילמא", "אתי", "למיכל", "מיניה", "ורבנן", "סברי", "לא", "גזרינן"]

def words : List String := paragraph18 ++ paragraph19
abbrev searchDue (yehuda alreadySearched prohibited : Bool) := !alreadySearched && !(yehuda && prohibited)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["אלא", "רבי", "יהודה", "נמי", "אם", "לא", "בדק", "קאמר"]) ∧
    (searchDue true a false = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 15 = ["מקמי", "איסורא", "אין", "בתר", "איסורא", "לא", "גזירה", "דילמא", "אתי", "למיכל", "מיניה", "ורבנן", "סברי", "לא", "גזרינן"]) ∧
    (searchDue true a p ≠ searchDue false a p ↔ a = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.MissedSearchAndTheProhibitionBoundary
