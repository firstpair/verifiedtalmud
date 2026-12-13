import VerifiedTalmud.Catalog
/-! 93b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoSinews
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "שני", "גידין", "הן", "הפנימי", "סמוך", "לעצם", "אסור", "וחייבין", "עליו", "חיצון", "סמוך", "לבשר", "אסור", "ואין", "חייבין", "עליו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["רב", "יהודה"] else
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem location :
    witness «rav-yehudah-b-yechezkel» = [1] ∧
    witness «shmuel-(amora)» = [4] ∧
    atWords ["הפנימי", "סמוך", "לעצם"] = [8] ∧
    atWords ["חיצון", "סמוך", "לבשר"] = [14] := by decide

theorem contrast :
    witness «rav-yehudah-b-yechezkel» = [1] ∧
    witness «shmuel-(amora)» = [4] ∧
    atWords ["אסור"] = [11, 17] ∧
    atWords ["אסור", "וחייבין", "עליו"] = [11] ∧
    atWords ["אסור", "ואין", "חייבין", "עליו"] = [17] := by decide

end Talmud.TwoSinews
