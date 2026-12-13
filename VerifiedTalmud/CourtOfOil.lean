import VerifiedTalmud.Catalog
/-! 72b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.CourtOfOil
open Catalog

def words : List String := ["ואמרי'", "מאן", "רבותינו", "אמר", "רב", "יהודה", "אמר", "שמואל", "בי", "דינא", "דשרו", "מישחא", "וסברי", "לה", "כר'", "יוסי", "דאמר", "זמנו", "של", "שטר", "מוכיח", "עליו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["רב", "יהודה"] else
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  if p = «rabbi-yose-b-chalafta» then atWords ["יוסי"] else
  []

theorem court :
    witness «rav-yehudah-b-yechezkel» = [4] ∧
    witness «shmuel-(amora)» = [7] ∧
    atWords ["מאן", "רבותינו"] = [1] ∧
    atWords ["בי", "דינא", "דשרו", "מישחא"] = [8] := by decide

theorem date :
    witness «shmuel-(amora)» = [7] ∧
    witness «rabbi-yose-b-chalafta» = [15] ∧
    atWords ["וסברי", "לה"] = [12] ∧
    atWords ["זמנו", "של", "שטר", "מוכיח", "עליו"] = [17] := by decide

end Talmud.CourtOfOil
