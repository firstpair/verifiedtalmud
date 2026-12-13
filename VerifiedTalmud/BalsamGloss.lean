import VerifiedTalmud.Catalog
/-! 62b:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BalsamGloss
open Catalog

def words : List String := ["(עמוס", "ו,", "ו)", "וראשית", "שמנים", "ימשחו", "אמר", "רב", "יהודה", "אמר", "שמואל", "זה", "פלייטון"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["רב", "יהודה"] else
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem quotation :
    witness «rav-yehudah-b-yechezkel» = [7] ∧
    witness «shmuel-(amora)» = [10] ∧
    atWords ["(עמוס", "ו,", "ו)"] = [0] ∧
    atWords ["וראשית", "שמנים", "ימשחו"] = [3] := by decide

theorem identification :
    witness «rav-yehudah-b-yechezkel» = [7] ∧
    witness «shmuel-(amora)» = [10] ∧
    atWords ["אמר"] = [6, 9] ∧
    atWords ["אמר", "שמואל", "זה", "פלייטון"] = [9] := by decide

end Talmud.BalsamGloss
