import VerifiedTalmud.Catalog
/-! 21b:6–7. The first flag marks a practice that draws customers. The second marks that the other party can answer in kind. The shopkeeper’s reply shows the other can match him. The passage contrasts this with cutting off a livelihood. -/
namespace Talmud.ShopkeeperNutsObjection
open Catalog

def paragraph6 : List String := ["א\"ל", "רבינא", "לרבא", "לימא", "רב", "הונא", "דאמר", "כרבי", "יהודה", "דתנן", "רבי", "יהודה", "אומר", "לא", "יחלק", "חנוני", "קליות", "ואגוזין", "לתינוקות", "מפני", "שמרגילן", "אצלו", "וחכמים", "מתירין"]
def paragraph7 : List String := ["אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרבי", "יהודה", "התם", "אלא", "דאמר", "ליה", "אנא", "קמפלגינא", "אמגוזי", "את", "פלוג", "שיוסקי", "אבל", "הכא", "אפילו", "רבנן", "מודו", "דא\"ל", "קא", "פסקת", "ליה", "לחיותי"]

def words : List String := paragraph6 ++ paragraph7
abbrev objection (rival canMatch : Bool) := rival && !canMatch

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["לרבא"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["לא", "יחלק", "חנוני", "קליות", "ואגוזין", "לתינוקות"]) ∧
    (objection true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 6 = ["אנא", "קמפלגינא", "אמגוזי", "את", "פלוג", "שיוסקי"]) ∧
    (objection r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShopkeeperNutsObjection
