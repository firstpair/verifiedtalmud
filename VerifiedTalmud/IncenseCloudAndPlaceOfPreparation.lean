import VerifiedTalmud.Catalog
/-! 53a:2–5. Contrast the Sages’ inside requirement and the Sadducean outside reading of the cloud verse. Distinguish the smoke raiser from the other ingredients. Hold location fixed. -/
namespace Talmud.IncenseCloudAndPlaceOfPreparation
open Catalog

def paragraph2 : List String := ["ת\"ר", "(ויקרא", "טז,", "יג)", "ונתן", "את", "הקטורת", "על", "האש", "לפני", "ה'", "שלא", "יתקן", "מבחוץ", "ויכניס", "להוציא", "מלבן", "של", "צדוקין", "שאומרים", "יתקן", "מבחוץ", "ויכניס"]
def paragraph3 : List String := ["מאי", "דרוש", "(ויקרא", "טז,", "ב)", "כי", "בענן", "אראה", "על", "הכפורת", "מלמד", "שיתקן", "מבחוץ", "ויכניס"]
def paragraph4 : List String := ["אמרו", "להם", "חכמים", "והלא", "כבר", "נאמר", "ונתן", "את", "הקטורת", "על", "האש", "לפני", "ה'", "אם", "כן", "מה", "ת\"ל", "כי", "בענן", "אראה", "על", "הכפורת"]
def paragraph5 : List String := ["מלמד", "שנותן", "בה", "מעלה", "עשן", "ומניין", "שנותן", "בה", "מעלה", "עשן", "שנאמר", "(ויקרא", "טז,", "יג)", "וכסה", "ענן", "הקטורת", "את", "הכפורת", "הא", "לא", "נתן", "בה", "מעלה", "עשן", "או", "שחיסר", "אחת", "מכל", "סמניה", "חייב", "מיתה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev placeTest (inside sages : Bool) := inside == sages
abbrev completeMixture (riser missingSpice : Bool) := riser && !missingSpice

theorem textualCase (i : Bool) :
    ((words.drop 11).take 4 = ["שלא", "יתקן", "מבחוץ", "ויכניס"] ∧
     (words.drop 33).take 4 = ["מלמד", "שיתקן", "מבחוץ", "ויכניס"]) ∧
    (placeTest i true = !(placeTest i false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r m : Bool) :
    ((words.drop 59).take 5 = ["מלמד", "שנותן", "בה", "מעלה", "עשן"] ∧
     (words.drop 78).take 13 = ["הא", "לא", "נתן", "בה", "מעלה", "עשן", "או", "שחיסר", "אחת", "מכל", "סמניה", "חייב", "מיתה"]) ∧
    (completeMixture r m = false ↔ r = false ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.IncenseCloudAndPlaceOfPreparation
