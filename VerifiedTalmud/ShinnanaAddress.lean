import VerifiedTalmud.Catalog
/-! 25b:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ShinnanaAddress
open Catalog

def words : List String := ["א\"ל", "שמואל", "לרב", "יהודה", "שיננא", "לא", "תעביד", "עובדא", "עד", "שישעיר", "ומי", "אמר", "שמואל", "הכי", "והאמר", "שמואל", "אחת", "זו", "ואחת", "זו", "חוששת"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["לרב", "יהודה"] else
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem adressees :
    witness «rav-yehudah-b-yechezkel» = [2] ∧
    witness «shmuel-(amora)» = [1, 12, 15] ∧
    atWords ["לרב", "יהודה", "שיננא"] = [2] ∧
    atWords ["לא", "תעביד", "עובדא", "עד", "שישעיר"] = [5] := by decide

theorem challenge :
    witness «rav-yehudah-b-yechezkel» = [2] ∧
    witness «shmuel-(amora)» = [1, 12, 15] ∧
    atWords ["שמואל"] = [1, 12, 15] ∧
    atWords ["אחת", "זו", "ואחת", "זו", "חוששת"] = [16] := by decide

end Talmud.ShinnanaAddress
