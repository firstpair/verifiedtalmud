import VerifiedTalmud.Catalog
/-! 154b:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AcknowledgedDeedReport
open Catalog

def words : List String := ["ברם", "נראין", "דברי", "רבינו", "יוסף", "דאמר", "רבינו", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "זו", "דברי", "חכמים", "אבל", "רבי", "מאיר", "אומר", "מודה", "בשטר", "שכתבו", "שצריך", "לקיימו", "ומאי", "דברי", "הכל", "דרבנן", "לגבי", "רבי", "מאיר", "דברי", "הכל", "היא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yosef-b-chiyya» then atWords ["רבינו", "יוסף"] else
  if p = «rav-yehudah-b-yechezkel» then atWords ["רב", "יהודה"] else
  if p = «shmuel-(amora)» then atWords ["אמר", "שמואל"] else
  if p = «rabbi-meir» then atWords ["רבי", "מאיר"] else
  []

theorem premise :
    witness «rav-yosef-b-chiyya» = [3, 6] ∧
    witness «rav-yehudah-b-yechezkel» = [9] ∧
    witness «shmuel-(amora)» = [11] ∧
    atWords ["רבינו", "יוסף"] = [3, 6] ∧
    atWords ["אמר", "רב", "יהודה", "אמר", "שמואל"] = [8] := by decide

theorem analysis :
    witness «rav-yosef-b-chiyya» = [3, 6] ∧
    witness «rav-yehudah-b-yechezkel» = [9] ∧
    witness «shmuel-(amora)» = [11] ∧
    witness «rabbi-meir» = [17, 30] ∧
    atWords ["זו", "דברי", "חכמים"] = [13] ∧
    atWords ["מודה", "בשטר", "שכתבו", "שצריך", "לקיימו"] = [20] := by decide

end Talmud.AcknowledgedDeedReport
