import VerifiedTalmud.Catalog
/-! 29b:7–10. Model the proposed test under the ordinary handover rule. The objection questions its applicability in levirate marriage. If the independent rule removes the requirement, lack of a handover requirement is consistent with either classification. -/
namespace Talmud.RabbahHandoverQuestion
open Catalog

def paragraph7 : List String := ["בעי", "רבה", "מאמר", "לב\"ש", "נישואין", "עושה", "או", "אירוסין", "עושה", "אמר", "ליה", "אביי", "למאי", "הלכתא"]
def paragraph8 : List String := ["אילימא", "ליורשה", "וליטמא", "לה", "ולהפר", "נדריה", "השתא", "ארוסה", "בעלמא", "תני", "ר'", "חייא", "אשתו", "ארוסה", "לא", "אונן", "ולא", "מטמא", "לה", "וכן", "היא", "לא", "אוננת", "ולא", "מטמאת", "לו", "מתה", "אינו", "יורשה", "מת", "הוא", "גובה", "כתובתה", "עבד", "בה", "מאמר", "מיבעיא"]
def paragraph9 : List String := ["ואלא", "לענין", "מסירה", "לחופה", "מאי", "נישואין", "עושה", "ולא", "בעיא", "מסירה", "לחופה", "או", "דלמא", "אירוסין", "עושה", "ובעיא", "מסירה", "לחופה"]
def paragraph10 : List String := ["א\"ל", "השתא", "לא", "עבד", "בה", "מאמר", "כתיב", "(דברים", "כה,", "ה)", "יבמה", "יבא", "עליה", "בעל", "כרחה", "עבד", "בה", "מאמר", "מיבעיא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev needs (ordinary marriage : Bool) := ordinary && !marriage

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 25).take 1 = ["חייא"]) else
  false

theorem textualCase (ordinary : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 56).take 6 = ["נישואין", "עושה", "ולא", "בעיא", "מסירה", "לחופה"] ∧
     (words.drop 62).take 7 = ["או", "דלמא", "אירוסין", "עושה", "ובעיא", "מסירה", "לחופה"]) ∧
    (needs ordinary true ≠ needs ordinary false ↔ ordinary = true) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> decide

theorem consequence (ordinary : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 71).take 4 = ["לא", "עבד", "בה", "מאמר"] ∧
     (words.drop 47).take 4 = ["עבד", "בה", "מאמר", "מיבעיא"]) ∧
    ((needs ordinary true = false ∧ needs ordinary false = false) ↔ ordinary = false) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> decide

end Talmud.RabbahHandoverQuestion
