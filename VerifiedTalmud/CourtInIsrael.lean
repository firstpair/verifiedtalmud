import VerifiedTalmud.Catalog
/-! 14a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.CourtInIsrael
open Catalog

def words : List String := ["האי", "ישראל", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתני", "רב", "שמואל", "בר", "יהודה", "בישראל", "בב\"ד", "של", "ישראל", "ולא", "בבית", "דין", "של", "עובדי", "כוכבים", "תרי", "בישראל", "כתיבי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-shmuel-b-yehudah» then atWords ["רב", "שמואל", "בר", "יהודה"] else
  []

theorem premise :
    witness «rav-shmuel-b-yehudah» = [9] ∧
    atWords ["בישראל", "בב\"ד", "של", "ישראל"] = [13] ∧
    atWords ["ולא", "בבית", "דין", "של", "עובדי", "כוכבים"] = [17] := by decide

theorem analysis :
    witness «rav-shmuel-b-yehudah» = [9] ∧
    atWords ["בישראל"] = [13, 24] ∧
    atWords ["תרי", "בישראל", "כתיבי"] = [23] := by decide

end Talmud.CourtInIsrael
