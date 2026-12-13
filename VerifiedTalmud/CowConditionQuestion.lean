import VerifiedTalmud.Catalog
/-! 10b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.CowConditionQuestion
open Catalog

def words : List String := ["אי", "הכי", "אימא", "סיפא", "אמר", "רבי", "יהודה", "אף", "כשאמרו", "בית", "שמאי", "לא", "אמרו", "אלא", "באומר", "הרי", "הן", "עלי", "קרבן", "פרה", "מי", "קא", "מתפיס", "בה", "מידי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehudah-b-ilai» then atWords ["רבי", "יהודה"] else
  []

theorem premise :
    witness «rabbi-yehudah-b-ilai» = [5] ∧
    atWords ["לא", "אמרו", "אלא", "באומר"] = [11] ∧
    atWords ["הרי", "הן", "עלי", "קרבן"] = [15] := by decide

theorem analysis :
    witness «rabbi-yehudah-b-ilai» = [5] ∧
    atWords ["פרה", "מי", "קא", "מתפיס", "בה", "מידי"] = [19] := by decide

end Talmud.CowConditionQuestion
