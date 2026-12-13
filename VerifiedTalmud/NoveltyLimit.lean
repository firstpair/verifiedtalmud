import VerifiedTalmud.Catalog
/-! 13b:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.NoveltyLimit
open Catalog

def words : List String := ["והא", "מהיכא", "תיתי", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "משום", "דהוה", "דבר", "הבא", "לידון", "בדבר", "החדש", "ואין", "בו", "אלא", "חידושו", "בלבד"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna-b-r-yehoshua» then atWords ["רב", "הונא", "בריה", "דרב", "יהושע"] else
  []

theorem category :
    witness «rav-huna-b-r-yehoshua» = [4] ∧
    atWords ["דבר", "הבא", "לידון", "בדבר", "החדש"] = [11] := by decide

theorem limit :
    witness «rav-huna-b-r-yehoshua» = [4] ∧
    atWords ["ואין", "בו", "אלא", "חידושו", "בלבד"] = [16] := by decide

end Talmud.NoveltyLimit
