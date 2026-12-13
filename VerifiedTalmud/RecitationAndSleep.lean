import VerifiedTalmud.Catalog
/-! 14a:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RecitationAndSleep
open Catalog

def words : List String := ["ריב\"ל", "לייט", "אמאן", "דגני", "אפרקיד", "איני", "והאמר", "רב", "יוסף", "פרקדן", "לא", "יקרא", "קרית", "שמע", "קרית", "שמע", "הוא", "דלא", "יקרא", "הא", "מגנא", "שפיר", "דמי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehoshua-b-levi» then atWords ["ריב\"ל"] else
  if p = «rav-yosef-b-chiyya» then atWords ["רב", "יוסף"] else
  []

theorem contrast :
    witness «rabbi-yehoshua-b-levi» = [0] ∧
    witness «rav-yosef-b-chiyya» = [7] ∧
    atWords ["דגני", "אפרקיד"] = [3] ∧
    atWords ["פרקדן", "לא", "יקרא", "קרית", "שמע"] = [9] := by decide

theorem inference :
    witness «rav-yosef-b-chiyya» = [7] ∧
    atWords ["קרית", "שמע"] = [12, 14] ∧
    atWords ["הא", "מגנא", "שפיר", "דמי"] = [19] := by decide

end Talmud.RecitationAndSleep
