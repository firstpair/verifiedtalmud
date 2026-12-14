import VerifiedTalmud.Catalog
/-! 15a:17. The flags record that a suitable object stands there and that it was relied upon before the Sabbath. Rav’s reply to Rav Huna turns on the lack of prior reliance. -/
namespace Talmud.PalmTreeSidePost
open Catalog

def words : List String := ["תא", "שמע", "דרב", "הוה", "יתיב", "בההוא", "מבואה", "הוה", "יתיב", "רב", "הונא", "קמיה", "אמר", "ליה", "לשמעיה", "זיל", "אייתי", "לי", "כוזא", "דמיא", "עד", "דאתא", "נפל", "לחיא", "אחוי", "ליה", "בידיה", "קם", "אדוכתיה", "אמר", "ליה", "רב", "הונא", "לא", "סבר", "לה", "מר", "לסמוך", "אדיקלא", "אמר", "דמי", "האי", "מרבנן", "כמאן", "דלא", "פרשי", "אינשי", "שמעתא", "מי", "סמכינן", "עליה", "מאתמול"]

abbrev valid (present reliedBefore : Bool) := present && reliedBefore

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דרב"]) else
  if p = «rav-huna» then decide ((words.drop 10).take 1 = ["הונא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 37).take 2 = ["לסמוך", "אדיקלא"]) ∧
    (valid true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 48).take 4 = ["מי", "סמכינן", "עליה", "מאתמול"]) ∧
    (valid p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PalmTreeSidePost
