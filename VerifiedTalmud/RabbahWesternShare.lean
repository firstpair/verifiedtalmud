import VerifiedTalmud.Catalog
/-! 175b:10–12. For an inherited debt collected after death, the reported rule awards an extra share exactly on collection in land. The resolution distinguishes Rabbah’s report from his own ruling. It leaves the attribution in place. -/
namespace Talmud.RabbahWesternShare
open Catalog

def paragraph10 : List String := ["ומי", "אמר", "רבה", "הכי", "והא", "אמר", "רבה", "גבו", "קרקע", "יש", "לו", "גבו", "מעות", "אין", "לו"]
def paragraph11 : List String := ["וכי", "תימא", "איפוך", "דרבה", "לעולא", "ודעולא", "לרבה", "והא", "אמר", "עולא", "דבר", "תורה", "בעל", "חוב", "דיניה", "בזבורית"]
def paragraph12 : List String := ["(אלא)", "רבה", "טעמא", "דבני", "מערבא", "קאמר", "וליה", "לא", "סבירא", "ליה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
def extra (speaker : Person) (report land : Bool) := decide (speaker = «rabbah-b-nachmani») && report && land

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["רבה"]) else
  if p = «ulla» then decide ((words.drop 24).take 1 = ["עולא"]) else
  false

theorem textualCase (land : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 7).take 8 = ["גבו", "קרקע", "יש", "לו", "גבו", "מעות", "אין", "לו"] ∧
     (words.drop 33).take 4 = ["טעמא", "דבני", "מערבא", "קאמר"]) ∧
    (extra «rabbah-b-nachmani» true land = true ↔ land = true) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

theorem consequence (land : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 17).take 5 = ["איפוך", "דרבה", "לעולא", "ודעולא", "לרבה"] ∧
     (words.drop 37).take 4 = ["וליה", "לא", "סבירא", "ליה"]) ∧
    (extra «rabbah-b-nachmani» true land ≠ extra «rabbah-b-nachmani» false land ↔ land = true) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

end Talmud.RabbahWesternShare
