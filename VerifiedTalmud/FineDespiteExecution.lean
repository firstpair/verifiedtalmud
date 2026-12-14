import VerifiedTalmud.Catalog
/-! 38b:6–7. The first flag marks liability to execution; the second, the principle that the fine is a novelty of the Torah. He holds the novelty principle, so the fine is paid even with execution; the Gemara therefore gives him a different reading, like Rabbi Akiva of the Mishnah. -/
namespace Talmud.FineDespiteExecution
open Catalog

def paragraph6 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "קרי", "ביה", "אשר", "לא", "ארוסה", "ארוסה", "בת", "סקילה", "היא", "ס\"ד", "אמינא", "הואיל", "וחידוש", "הוא", "שחידשה", "תורה", "בקנס", "אע\"ג", "דמיקטיל", "משלם"]
def paragraph7 : List String := ["ולרבה", "דאמר", "חידוש", "הוא", "שחידשה", "תורה", "בקנס", "אע\"ג", "דמיקטיל", "משלם", "מאי", "איכא", "למימר", "סבר", "לה", "כרבי", "עקיבא", "דמתניתין"]

def words : List String := paragraph6 ++ paragraph7
abbrev pays (executed novelty : Bool) := !executed || novelty

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 6 = ["אמר", "רב", "נחמן", "בר", "יצחק", "קרי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 25).take 2 = ["ולרבה", "דאמר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 40).take 3 = ["כרבי", "עקיבא", "דמתניתין"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 4 = ["ארוסה", "בת", "סקילה", "היא"]) ∧
    (pays true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 7 = ["ולרבה", "דאמר", "חידוש", "הוא", "שחידשה", "תורה", "בקנס"]) ∧
    (pays true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FineDespiteExecution
