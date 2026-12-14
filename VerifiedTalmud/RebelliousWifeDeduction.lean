import VerifiedTalmud.Catalog
/-! 63a:4–5. Seven dinars are deducted each week. Take two weeks as an example. True records marital relations and false work. -/
namespace Talmud.RebelliousWifeDeduction
open Catalog

def paragraph4 : List String := ["מתני׳", "המורדת", "על", "בעלה", "פוחתין", "לה", "מכתובתה", "שבעה", "דינרין", "בשבת", "ר'", "יהודה", "אומר", "שבעה", "טרפעיקין", "עד", "מתי", "הוא", "פוחת", "עד", "כנגד", "כתובתה", "ר'", "יוסי", "אומר", "לעולם", "הוא", "פוחת", "והולך", "עד", "שאם", "תפול", "לה", "ירושה", "ממקום", "אחר", "גובה", "הימנה", "וכן", "המורד", "על", "אשתו", "מוסיפין", "על", "כתובתה", "שלשה", "דינרין", "בשבת", "ר'", "יהודה", "אומר", "שלשה", "טרפעיקין:"]
def paragraph5 : List String := ["גמ׳", "מורדת", "ממאי", "רב", "הונא", "אמר", "מתשמיש", "המטה", "ר'", "יוסי", "ברבי", "חנינא", "אמר", "ממלאכה", "תנן", "וכן", "המורד", "על", "אשתו", "בשלמא", "למ\"ד", "מתשמיש", "לחיי", "אלא", "למאן", "דאמר", "ממלאכה", "מי", "משועבד", "לה", "אין", "באומר", "איני", "זן", "ואיני", "מפרנס"]

def words : List String := paragraph4 ++ paragraph5
abbrev refusesIntimacy (p : Person) : Option Bool := if p = «rav-huna» then some true else if p = «rabbi-yose-b-chanina» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["יהודה", "אומר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 2 = ["יוסי", "אומר"]) else
  if p = «rav-huna» then decide ((words.drop 57).take 1 = ["הונא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 62).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (d w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 6 = ["פוחתין", "לה", "מכתובתה", "שבעה", "דינרין", "בשבת"]) ∧
    (d = 7 * w → w = 2 → d = 14) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 56).take 5 = ["רב", "הונא", "אמר", "מתשמיש", "המטה"] ∧
     (words.drop 62).take 5 = ["יוסי", "ברבי", "חנינא", "אמר", "ממלאכה"]) ∧
    (refusesIntimacy «rav-huna» = some true ∧ refusesIntimacy «rabbi-yose-b-chanina» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RebelliousWifeDeduction
