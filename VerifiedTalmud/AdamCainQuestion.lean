import VerifiedTalmud.Catalog
/-! 58b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AdamCainQuestion
open Catalog

def words : List String := ["אמר", "רב", "הונא", "כותי", "מותר", "בבתו", "וא\"ת", "מפני", "מה", "לא", "נשא", "אדם", "את", "בתו", "כדי", "שישא", "קין", "את", "אחותו", "משום", "עולם", "חסד", "יבנה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna» then atWords ["רב", "הונא"] else
  if p = «adam» then atWords ["אדם"] else
  if p = «cain» then atWords ["קין"] else
  []

theorem question :
    witness «rav-huna» = [1] ∧
    witness «adam» = [11] ∧
    atWords ["מפני", "מה"] = [7] ∧
    atWords ["לא", "נשא", "אדם", "את", "בתו"] = [9] := by decide

theorem answer :
    witness «adam» = [11] ∧
    witness «cain» = [16] ∧
    atWords ["כדי", "שישא", "קין", "את", "אחותו"] = [14] ∧
    atWords ["עולם", "חסד", "יבנה"] = [20] := by decide

end Talmud.AdamCainQuestion
