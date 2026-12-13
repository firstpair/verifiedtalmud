import VerifiedTalmud.Catalog
/-! 115b:16. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.InternalObjections
open Catalog

def words : List String := ["אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "הכי", "אמרינן", "משמיה", "דריש", "לקיש", "כל", "מה", "הצד", "מגופו", "פרכינן", "מעלמא", "לא", "פרכינן"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-mordekhai» then atWords ["רב", "מרדכי"] else
  if p = «rav-ashi» then atWords ["לרב", "אשי"] else
  if p = «rabbi-shimon-b-lakish» then atWords ["דריש", "לקיש"] else
  []

theorem attribution :
    witness «rav-mordekhai» = [2] ∧
    witness «rav-ashi» = [4] ∧
    witness «rabbi-shimon-b-lakish» = [9] ∧
    atWords ["משמיה", "דריש", "לקיש"] = [8] ∧
    atWords ["כל", "מה", "הצד"] = [11] := by decide

theorem limits :
    witness «rav-mordekhai» = [2] ∧
    witness «rabbi-shimon-b-lakish» = [9] ∧
    atWords ["פרכינן"] = [15, 18] ∧
    atWords ["מגופו", "פרכינן"] = [14] ∧
    atWords ["מעלמא", "לא", "פרכינן"] = [16] := by decide

end Talmud.InternalObjections
