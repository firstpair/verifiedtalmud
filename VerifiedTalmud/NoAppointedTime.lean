import VerifiedTalmud.Catalog
/-! 131a:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.NoAppointedTime
open Catalog

def words : List String := ["מאי", "טעמא", "אמר", "רב", "יוסף", "לפי", "שאין", "קבוע", "להם", "זמן", "אמר", "ליה", "אביי", "אדרבה", "מדאין", "קבוע", "להם", "זמן"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yosef-b-chiyya» then atWords ["רב", "יוסף"] else
  if p = «abaye» then atWords ["אביי"] else
  []

theorem premise :
    witness «rav-yosef-b-chiyya» = [3] ∧
    witness «abaye» = [12] ∧
    atWords ["שאין", "קבוע", "להם", "זמן"] = [6] ∧
    atWords ["מדאין", "קבוע", "להם", "זמן"] = [14] := by decide

theorem reversal :
    witness «rav-yosef-b-chiyya» = [3] ∧
    witness «abaye» = [12] ∧
    atWords ["קבוע", "להם", "זמן"] = [7, 15] ∧
    atWords ["אמר", "ליה", "אביי", "אדרבה"] = [10] := by decide

end Talmud.NoAppointedTime
