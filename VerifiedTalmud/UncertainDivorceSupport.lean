import VerifiedTalmud.Catalog
/-! 47b:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.UncertainDivorceSupport
open Catalog

def words : List String := ["במגורשת", "ואינה", "מגורשת", "וכדרבי", "זירא", "דאמר", "ר'", "זירא", "אמר", "ר'", "ירמיה", "בר", "אבא", "אמר", "שמואל", "כל", "מקום", "שאמרו", "חכמים", "מגורשת", "ואינה", "מגורשת", "בעלה", "חייב", "במזונותיה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-zera» then atWords ["זירא"] else
  if p = «rav-yirmeyah-b-abba» then atWords ["ירמיה", "בר", "אבא"] else
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem transmission :
    witness «rav-zera» = [4, 7] ∧
    witness «rav-yirmeyah-b-abba» = [10] ∧
    witness «shmuel-(amora)» = [14] ∧
    atWords ["אמר"] = [8, 13] ∧
    atWords ["אמר", "שמואל"] = [13] := by decide

theorem maintenance :
    witness «rav-zera» = [4, 7] ∧
    witness «shmuel-(amora)» = [14] ∧
    atWords ["ואינה", "מגורשת"] = [1, 20] ∧
    atWords ["מגורשת", "ואינה", "מגורשת"] = [19] ∧
    atWords ["בעלה", "חייב", "במזונותיה"] = [22] := by decide

end Talmud.UncertainDivorceSupport
