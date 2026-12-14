import VerifiedTalmud.Catalog
/-! 23b:10. Record the report transmitted by Rav Yosef from Rav Yehuda in Shmuel’s name. The second report comes through Rav Beivai, who is not entered in this record. The passage goes on to treat both rulings as lenient. -/
namespace Talmud.TwoReportsFromShmuel
open Catalog

def words : List String := ["ר'", "יוסי", "אומר", "כו':", "איתמר", "אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "יוסי", "ורב", "ביבי", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "עקיבא"]

abbrev reported (p : Person) : Option Person := if p = «rav-yosef-b-chiyya» then some «rabbi-yose-b-chalafta» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 1 = ["יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 1 = ["יוסי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 11 = ["אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "יוסי"]) ∧
    (reported «rav-yosef-b-chiyya» = some «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 10 = ["ורב", "ביבי", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "עקיבא"]) ∧
    (reported «rav-yosef-b-chiyya» ≠ some «rabbi-akiva» ∧ reported «rav-yehudah-b-yechezkel» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReportsFromShmuel
