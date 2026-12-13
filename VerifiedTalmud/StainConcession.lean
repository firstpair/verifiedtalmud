import VerifiedTalmud.Catalog
/-! 71a:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.StainConcession
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "אינה", "מטמאה", "משום", "כתם", "מפני", "שנעקר", "משמתה", "ומודה", "רבי", "יהודה", "ביושבת", "על", "משבר", "ומתה", "ויצאה", "ממנה", "רביעית", "דם", "שהיא", "מטמאה", "משום", "כתם", "אמר", "רבי", "יוסי", "לפיכך", "אינה", "מטמאה", "באהל"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehudah-b-ilai» then atWords ["רבי", "יהודה"] else
  if p = «rabbi-yose-b-chalafta» then atWords ["רבי", "יוסי"] else
  []

theorem exceptionCase :
    witness «rabbi-yehudah-b-ilai» = [0, 11] ∧
    atWords ["רבי", "יהודה"] = [0, 11] ∧
    atWords ["אינה", "מטמאה", "משום", "כתם"] = [3] ∧
    atWords ["ומודה", "רבי", "יהודה"] = [10] ∧
    atWords ["שהיא", "מטמאה", "משום", "כתם"] = [21] := by decide

theorem categories :
    witness «rabbi-yehudah-b-ilai» = [0, 11] ∧
    witness «rabbi-yose-b-chalafta» = [26] ∧
    atWords ["מטמאה", "משום", "כתם"] = [4, 22] ∧
    atWords ["לפיכך", "אינה", "מטמאה", "באהל"] = [28] := by decide

end Talmud.StainConcession
