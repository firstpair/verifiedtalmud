import VerifiedTalmud.Catalog
/-! 31b:6–7. The first flag selects Rabbi Yosei’s view, the second says the dismantling is to rebuild in the same place. For Rabbi Yosei only that counts as dismantling. The Tabernacle was rebuilt elsewhere, but since the camp moved by God’s word it counts as rebuilding in its place, so Rabbi Yosei’s view stands. -/
namespace Talmud.DismantlingToRebuildInPlace
open Catalog

def paragraph6 : List String := ["כחס", "על", "הנר", "כו':", "ר'", "יוסי", "כמאן", "ס\"ל", "אי", "כר'", "יהודה", "ס\"ל", "אפילו", "בהנך", "נמי", "ליחייב", "ואי", "כר\"ש", "ס\"ל", "פתילה", "נמי", "ליפטר", "אמר", "עולא", "לעולם", "כר'", "יהודה", "ס\"ל", "וקסבר", "ר'", "יוסי", "סותר", "על", "מנת", "לבנות", "במקומו", "הוי", "סותר", "על", "מנת", "לבנות", "שלא", "במקומו", "לא", "הוי", "סותר"]
def paragraph7 : List String := ["א\"ל", "רבה", "מכדי", "כל", "מלאכות", "ילפינן", "להו", "ממשכן", "והתם", "סותר", "ע\"מ", "לבנות", "שלא", "במקומו", "הוא", "א\"ל", "שאני", "התם", "כיון", "דכתיב", "(במדבר", "ט,", "יח)", "על", "פי", "ה'", "יחנו", "כסותר", "ע\"מ", "לבנות", "במקומו", "דמי"]

def words : List String := paragraph6 ++ paragraph7
abbrev isDismantling (yoseView rebuildSamePlace : Bool) : Bool := !yoseView || rebuildSamePlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 28).take 4 = ["וקסבר", "ר'", "יוסי", "סותר"]) else
  if p = «ulla» then decide ((words.drop 22).take 3 = ["אמר", "עולא", "לעולם"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 46).take 3 = ["א\"ל", "רבה", "מכדי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 31).take 7 = ["סותר", "על", "מנת", "לבנות", "במקומו", "הוי", "סותר"]) ∧
    (isDismantling true s = s ∧ isDismantling false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 73).take 5 = ["כסותר", "ע\"מ", "לבנות", "במקומו", "דמי"]) ∧
    (isDismantling true true = true ∧ isDismantling true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DismantlingToRebuildInPlace
