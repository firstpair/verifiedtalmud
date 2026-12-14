import VerifiedTalmud.Catalog
/-! 33a:16. Rav Yitzḥak bar Yosef transmits the ruling. The model records the authority to whom it is ascribed. Rav Aḥa son of Rav Huna transmits the second ruling from Rav Sheshet. -/
namespace Talmud.TeacherRulingReports
open Catalog

def words : List String := ["איתמר", "רב", "יצחק", "בר", "יוסף", "אמר", "ר'", "יוחנן", "הלכה", "כרבי", "יהודה", "רב", "אחא", "בר", "רב", "הונא", "אמר", "רב", "ששת", "הלכה", "כרבי", "יוסי"]

abbrev follows (p : Person) : Option Person := if p = «rabbi-yochanan-b-napacha» then some «rabbi-yehudah-b-ilai» else if p = «rav-sheshet» then some «rabbi-yose-b-chalafta» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 2).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["כרבי", "יהודה"]) else
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 12).take 4 = ["אחא", "בר", "רב", "הונא"]) else
  if p = «rav-sheshet» then decide ((words.drop 18).take 1 = ["ששת"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 3 = ["הלכה", "כרבי", "יהודה"]) ∧
    (follows «rabbi-yochanan-b-napacha» = some «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 3 = ["הלכה", "כרבי", "יוסי"]) ∧
    (follows «rav-sheshet» = some «rabbi-yose-b-chalafta» ∧ follows «rabbi-yochanan-b-napacha» ≠ follows «rav-sheshet») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeacherRulingReports
