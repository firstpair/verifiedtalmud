import VerifiedTalmud.Catalog
/-! 55a:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.CarryingPronoun
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אמר", "קרא", "(ויקרא", "טו,", "י)", "והנושא", "אותם", "אותם", "מיעוטא", "הוא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["רב", "אשי"] else
  []

theorem citation :
    witness «rav-ashi» = [1] ∧
    atWords ["והנושא", "אותם"] = [8] ∧
    atWords ["אותם"] = [9, 10] := by decide

theorem limitation :
    witness «rav-ashi» = [1] ∧
    atWords ["אותם", "אותם"] = [9] ∧
    atWords ["אותם", "מיעוטא", "הוא"] = [10] := by decide

end Talmud.CarryingPronoun
