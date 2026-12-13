import VerifiedTalmud.Catalog
/-! 105b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RabbaRavaDistinction
open Catalog

def words : List String := ["מילתא", "דאיבעיא", "ליה", "לרבא", "פשיטא", "ליה", "לרבה", "דאמר", "רבה", "שורי", "גנבת", "והוא", "אומר", "לא", "גנבתי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["לרבא"] else
  if p = «rabbah-b-nachmani» then atWords ["לרבה"] else
  []

theorem contrast :
    witness «rava» = [3] ∧
    witness «rabbah-b-nachmani» = [6] ∧
    atWords ["דאיבעיא", "ליה", "לרבא"] = [1] ∧
    atWords ["פשיטא", "ליה", "לרבה"] = [4] := by decide

theorem caseText :
    witness «rava» = [3] ∧
    witness «rabbah-b-nachmani» = [6] ∧
    atWords ["דאמר", "רבה"] = [7] ∧
    atWords ["שורי", "גנבת"] = [9] ∧
    atWords ["לא", "גנבתי"] = [13] := by decide

end Talmud.RabbaRavaDistinction
