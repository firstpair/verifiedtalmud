import VerifiedTalmud.Catalog
/-! 26b:10–12. It was fit through its mother, became unfit at birth, and was permitted again when shown to a sage. The flags record the blemish at birth and whether judges watched the birth. Judges were sitting there at the birth and saw the blemish at once. -/
namespace Talmud.JudgesPresentAtTheBirth
open Catalog

def paragraph10 : List String := ["לא", "צריכא", "דאחזי", "והדר", "אדחי", "והדר", "אחזי", "מאי", "א\"ל", "יש", "מוקצה"]
def paragraph11 : List String := ["איתיביה", "ושוין", "שאם", "נולד", "ומומו", "עמו", "שזה", "מן", "המוכן", "ואמאי", "נימא", "האי", "בכור", "מעיקרא", "הוה", "חזי", "אגב", "אמיה", "אתיליד", "ליה", "אדחי", "ליה", "אחזייה", "לחכם", "אשתרי", "ליה"]
def paragraph12 : List String := ["אמר", "אביי", "ואיתימא", "רב", "ספרא", "כגון", "דיתבי", "דייני", "התם"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev setAside (bornBlemished judgesPresent : Bool) := bornBlemished && !judgesPresent

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 37).take 2 = ["אמר", "אביי"]) else
  if p = «rav-safra» then decide ((words.drop 40).take 2 = ["רב", "ספרא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 29).take 8 = ["אתיליד", "ליה", "אדחי", "ליה", "אחזייה", "לחכם", "אשתרי", "ליה"]) ∧
    (setAside b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (j : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 42).take 4 = ["כגון", "דיתבי", "דייני", "התם"]) ∧
    (setAside true j = false ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.JudgesPresentAtTheBirth
