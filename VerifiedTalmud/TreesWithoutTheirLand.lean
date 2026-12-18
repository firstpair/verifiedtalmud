import VerifiedTalmud.Catalog
/-! 14b:11–12. The flag says whether the land is included. Only by claim. -/
namespace Talmud.TreesWithoutTheirLand
open Catalog

def paragraph11 : List String := ["אמר", "מר", "הקדיש", "אילנות", "פודה", "בשווין", "אמאי", "וליקדשו", "אגב", "ארעייהו", "וליפרקוה", "אגב", "ארעייהו"]
def paragraph12 : List String := ["וכי", "תימא", "אילנות", "אקדיש", "ארעא", "לא", "אקדיש", "והאמרי", "נהרדעי", "מאן", "דמזבן", "ליה", "דקלא", "לחבריה", "קני", "ליה", "משיפולא", "ועד", "תהומא", "לאו", "מי", "איתמר", "עלה", "בבא", "מחמת", "טענה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev byValue3269 (landIncluded : Bool) : Bool := !landIncluded

theorem textualCase  :
    ((words.drop 2).take 4 = ["הקדיש", "אילנות", "פודה", "בשווין"]) ∧
    (byValue3269 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 7 = ["לאו", "מי", "איתמר", "עלה", "בבא", "מחמת", "טענה:"]) ∧
    (byValue3269 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreesWithoutTheirLand
