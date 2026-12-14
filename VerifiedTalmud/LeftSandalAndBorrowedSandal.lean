import VerifiedTalmud.Catalog
/-! 103b:6–7. The Sages accepted a left sandal only after the fact, not at the outset. He had meant: give it to him and transfer ownership, so that the sandal is the man’s own. -/
namespace Talmud.LeftSandalAndBorrowedSandal
open Catalog

def paragraph6 : List String := ["אביי", "הוה", "קאי", "קמיה", "דרב", "יוסף", "אתאי", "יבמה", "לחלוץ", "אמר", "ליה", "הב", "ליה", "סנדלך", "יהיב", "ליה", "סנדלא", "דשמאלא", "א\"ל", "אימר", "דאמור", "רבנן", "דיעבד", "לכתחלה", "מי", "אמר"]
def paragraph7 : List String := ["א\"ל", "אי", "הכי", "סנדל", "שאין", "שלו", "נמי", "אימר", "דאמור", "רבנן", "דיעבד", "לכתחלה", "מי", "אמור", "א\"ל", "הכי", "קאמינא", "לך", "הב", "ליה", "ואקני", "ליה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev accepted (leftSandal afterTheFact : Bool) := !leftSandal || afterTheFact
abbrev properAtOutset (leftSandal ownedByYavam : Bool) := !leftSandal && ownedByYavam

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 6 = ["אביי", "הוה", "קאי", "קמיה", "דרב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 4 = ["קמיה", "דרב", "יוסף", "אתאי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 4 = ["יהיב", "ליה", "סנדלא", "דשמאלא"]) ∧
    (accepted true false = false ∧ accepted true true = true ∧ accepted false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 41).take 6 = ["הכי", "קאמינא", "לך", "הב", "ליה", "ואקני"]) ∧
    (properAtOutset false true = true ∧ properAtOutset false false = false ∧ properAtOutset true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LeftSandalAndBorrowedSandal
