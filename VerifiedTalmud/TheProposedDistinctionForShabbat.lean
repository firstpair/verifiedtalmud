import VerifiedTalmud.Catalog
/-! 51a:6–7. Track only the proposed enhanced liability. The argument distinguishes permission for Temple service on Shabbat from the daughter’s lack of that permission. The proposed enhancement is rejected for this violation. The passage leaves the service permission in place. -/
namespace Talmud.TheProposedDistinctionForShabbat
open Catalog

def paragraph6 : List String := ["מאי", "שנא", "מיניה", "דידיה"]
def paragraph7 : List String := ["סלקא", "דעתך", "אמינא", "איהו", "דאשתריא", "ליה", "שבת", "לגבי", "עבודה", "היא", "כיון", "דלא", "אשתריא", "שבת", "לגבה", "אימא", "תידון", "בשריפה", "קא", "משמע", "לן"]

def words : List String := paragraph6 ++ paragraph7
abbrev suggested1347 (hasServiceException : Bool) := !hasServiceException
abbrev applied1347 (_hasServiceException : Bool) := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["מאי", "שנא", "מיניה", "דידיה"] ∧
     (words.drop 7).take 6 = ["איהו", "דאשתריא", "ליה", "שבת", "לגבי", "עבודה"]) ∧
    (suggested1347 true = false ∧ suggested1347 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 13).take 12 = ["היא", "כיון", "דלא", "אשתריא", "שבת", "לגבה", "אימא", "תידון", "בשריפה", "קא", "משמע", "לן"]) ∧
    (suggested1347 h ≠ applied1347 h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheProposedDistinctionForShabbat
