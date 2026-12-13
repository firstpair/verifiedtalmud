import VerifiedTalmud.Catalog
/-! 16a:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GreatAndDifficult
open Catalog

def words : List String := ["מיתיבי", "דבר", "גדול", "דבר", "קשה", "אתה", "אומר", "דבר", "קשה", "או", "אינו", "אלא", "דבריו", "של", "גדול", "כשהוא", "אומר", "(שמות", "יח,", "כו)", "את", "הדבר", "הקשה", "יביאון", "אל", "משה", "הרי", "דבר", "קשה", "אמור"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «moses» then atWords ["משה"] else
  []

theorem readings :
    witness «moses» = [25] ∧
    atWords ["דבר", "גדול"] = [1] ∧
    atWords ["דבר", "קשה"] = [3, 7, 27] ∧
    atWords ["דבריו", "של", "גדול"] = [12] := by decide

theorem explicit :
    witness «moses» = [25] ∧
    atWords ["את", "הדבר", "הקשה", "יביאון", "אל", "משה"] = [20] ∧
    atWords ["הרי", "דבר", "קשה", "אמור"] = [26] := by decide

end Talmud.GreatAndDifficult
