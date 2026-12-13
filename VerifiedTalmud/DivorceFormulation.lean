import VerifiedTalmud.Catalog
/-! 5b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.DivorceFormulation
open Catalog

def words : List String := ["דתנן", "גופו", "של", "גט", "הרי", "את", "מותרת", "לכל", "אדם", "רבי", "יהודה", "אומר", "ודין", "דיהוי", "ליכי", "מינאי", "ספר", "תירוכין", "ואיגרת", "שבוקין"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehudah-b-ilai» then atWords ["רבי", "יהודה"] else
  []

theorem parties :
    witness «rabbi-yehudah-b-ilai» = [9] ∧
    atWords ["הרי", "את", "מותרת", "לכל", "אדם"] = [4] ∧
    atWords ["ליכי", "מינאי"] = [14] := by decide

theorem documents :
    witness «rabbi-yehudah-b-ilai» = [9] ∧
    atWords ["ספר", "תירוכין"] = [16] ∧
    atWords ["ואיגרת", "שבוקין"] = [18] := by decide

end Talmud.DivorceFormulation
