import VerifiedTalmud.Catalog
/-! 28a:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AltarAndPerson
open Catalog

def words : List String := ["אמר", "שמואל", "הא", "מני", "ר'", "אליעזר", "היא", "דאמר", "מחשבין", "מאכילת", "מזבח", "לאכילת", "אדם", "ומאכילת", "אדם", "לאכילת", "מזבח"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  if p = «rabbi-eliezer-b-hyrcanus» then atWords ["ר'", "אליעזר"] else
  []

theorem attribution :
    witness «shmuel-(amora)» = [1] ∧
    witness «rabbi-eliezer-b-hyrcanus» = [4] ∧
    atWords ["הא", "מני"] = [2] ∧
    atWords ["מאכילת", "מזבח", "לאכילת", "אדם"] = [9] := by decide

theorem converse :
    witness «shmuel-(amora)» = [1] ∧
    witness «rabbi-eliezer-b-hyrcanus» = [4] ∧
    atWords ["מזבח"] = [10, 16] ∧
    atWords ["אדם"] = [12, 14] ∧
    atWords ["ומאכילת", "אדם", "לאכילת", "מזבח"] = [13] := by decide

end Talmud.AltarAndPerson
