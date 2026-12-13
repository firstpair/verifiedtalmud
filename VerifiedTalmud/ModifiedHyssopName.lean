import VerifiedTalmud.Catalog
/-! 62b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ModifiedHyssopName
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "הני", "כופשני", "צוצייני", "כשרים", "לגבי", "מזבח", "והן", "הן", "תורין", "של", "רחבה", "מיתיבי", "(במדבר", "יט,", "ו)", "אזוב", "ולא", "אזוב", "יון", "ולא", "אזוב", "כוחלי", "ולא", "אזוב", "רומי", "ולא", "מדברי", "ולא", "כל", "אזוב", "שיש", "לו", "שם", "לווי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["אמר", "רב", "יהודה"] else
  []

theorem premise :
    witness «rav-yehudah-b-yechezkel» = [0] ∧
    atWords ["הני", "כופשני", "צוצייני", "כשרים", "לגבי", "מזבח"] = [3] ∧
    atWords ["והן", "הן", "תורין", "של", "רחבה"] = [9] := by decide

theorem analysis :
    witness «rav-yehudah-b-yechezkel» = [0] ∧
    atWords ["מיתיבי"] = [14] ∧
    atWords ["ולא", "כל", "אזוב", "שיש", "לו", "שם", "לווי"] = [30] := by decide

end Talmud.ModifiedHyssopName
