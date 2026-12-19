import VerifiedTalmud.Catalog
/-! 22a:15–18. Take Rabbi Yoḥanan’s reading that atonement uses the second pairing. For the unused animal of the first pair, contrast the community’s grazing and later sale with the proposed result for an individual. In Rava’s response the owner can still expect a lost animal to be found. An animal already rejected cannot regain fitness on this account, even if it subsequently goes missing. -/
namespace Talmud.LostIsNotRejected
open Catalog

def paragraph15 : List String := ["תנן", "השני", "ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה", "לפי", "שאין", "חטאת", "הציבור", "מתה", "הא", "דיחיד", "מתה"]
def paragraph16 : List String := ["וא\"ר", "יוחנן", "בעלי", "חיים", "נדחין", "וכשהוא", "מתכפר", "בשני", "שבזוג", "שני", "מתכפר"]
def paragraph17 : List String := ["ואידך", "קמא", "הוה", "ליה", "כי", "עיברה", "שנתה", "וטעמא", "דציבור", "הא", "דיחיד", "מתה"]
def paragraph18 : List String := ["אמר", "לך", "דחויין", "לחוד", "ואבודין", "לחוד", "מ\"ט", "אבודין", "דעתיה", "עליהון", "דילמא", "משתכחין", "דחויין", "לא", "הדרי", "מתחזיין"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
def context22ap16 : List String := ["וא\"ר", "יוחנן", "בעלי", "חיים", "נדחין", "וכשהוא", "מתכפר", "בשני", "שבזוג", "שני", "מתכפר"]
def context22ap10 : List String := ["אלא", "אמר", "רבא", "הכי", "קתני", "עברה", "שנתה", "ואבדה", "או", "אבדה", "ונמצאת", "בעלת", "מום", "אחר", "שכיפרו", "הבעלים", "מתה", "קודם", "שכיפרו", "הבעלים", "תרעה", "עד", "שתסתאב", "ותימכר"]
def leftOver (communal : Bool) := (communal, !communal)
def expectedAgain (lost rejected : Bool) := lost && !rejected
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context22ap16.drop 0).take 2 = ["וא\"ר", "יוחנן"]) else
  if p = «rava» then decide ((context22ap10.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 5 = ["לפי", "שאין", "חטאת", "הציבור", "מתה"] ∧
     (words.drop 19).take 3 = ["בעלי", "חיים", "נדחין"] ∧
     (words.drop 28).take 7 = ["ואידך", "קמא", "הוה", "ליה", "כי", "עיברה", "שנתה"]) ∧
    ((leftOver c).1 ≠ (leftOver c).2 ∧ (leftOver c).1 = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 42).take 4 = ["דחויין", "לחוד", "ואבודין", "לחוד"] ∧
     (words.drop 50).take 2 = ["דילמא", "משתכחין"] ∧
     (words.drop 53).take 3 = ["לא", "הדרי", "מתחזיין"]) ∧
    (expectedAgain l true = false ∧ expectedAgain l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LostIsNotRejected
