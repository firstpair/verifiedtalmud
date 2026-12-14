import VerifiedTalmud.Catalog
/-! 99a:5–8. The flags record a surface of four handbreadths and the intent that gives the spot importance. The first flag is false because the spot is small. -/
namespace Talmud.ThoughtMakesAPlace
open Catalog

def paragraph5 : List String := ["לא", "יעמוד", "אדם", "ברה\"י", "וכו':", "אמר", "רב", "יוסף", "השתין", "ורק", "חייב", "חטאת"]
def paragraph6 : List String := ["והא", "בעינן", "עקירה", "והנחה", "מעל", "גבי", "מקום", "ד'", "וליכא"]
def paragraph7 : List String := ["מחשבתו", "משויא", "ליה", "מקום", "דאי", "לא", "תימא", "הכי", "הא", "דאמר", "רבא", "זרק", "ונח", "בפי", "הכלב", "או", "בפי", "הכבשן", "חייב", "חטאת", "והא", "בעינן", "הנחה", "ע\"ג", "מקום", "ד'", "וליכא"]
def paragraph8 : List String := ["אלא", "מחשבתו", "משויא", "ליה", "מקום", "ה\"נ", "מחשבה", "משויא", "לה", "מקום"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev placed (fourByFour intended : Bool) := fourByFour || intended

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 30).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 7 = ["והא", "בעינן", "עקירה", "והנחה", "מעל", "גבי", "מקום"]) ∧
    (placed f false = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 4 = ["מחשבתו", "משויא", "ליה", "מקום"]) ∧
    (placed false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ThoughtMakesAPlace
