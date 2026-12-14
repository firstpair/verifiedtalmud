import VerifiedTalmud.Catalog
/-! 57a:15–17. The flags mark that the string is on the neck and that it is in the hair. A woman does not strangle herself, so strings on her neck are never tight. The flags mark strings in the ears and straps on the neck. Strings in the ears are allowed, straps on the neck are not. Ravina (taken as Ravina I) answers the objection. -/
namespace Talmud.StringsInTheEarsStrapsOnTheNeck
open Catalog

def paragraph15 : List String := ["אלא", "אמר", "רב", "יוסף", "היינו", "טעמא", "דרב", "הונא", "לפי", "שאין", "אשה", "חונקת", "את", "עצמה"]
def paragraph16 : List String := ["איתיביה", "אביי", "הבנות", "יוצאות", "בחוטין", "שבאזניהן", "אבל", "לא", "בחבקין", "שבצואריהן", "ואי", "אמרת", "אין", "אשה", "חונקת", "עצמה", "חבקין", "שבצואריהן", "אמאי", "לא"]
def paragraph17 : List String := ["אמר", "רבינא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev tightTied (onNeck inHair : Bool) : Bool := inHair && !onNeck
abbrev mayGoOut (inEars onNeck : Bool) : Bool := inEars && !onNeck

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רב", "יוסף"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 3 = ["טעמא", "דרב", "הונא"]) else
  if p = «abaye» then decide ((words.drop 14).take 3 = ["איתיביה", "אביי", "הבנות"]) else
  if p = «ravina-(i)» then decide ((words.drop 34).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 8).take 6 = ["לפי", "שאין", "אשה", "חונקת", "את", "עצמה"]) ∧
    (tightTied true h = false ∧ tightTied false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 16).take 8 = ["הבנות", "יוצאות", "בחוטין", "שבאזניהן", "אבל", "לא", "בחבקין", "שבצואריהן"]) ∧
    (mayGoOut true false = true ∧ mayGoOut e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.StringsInTheEarsStrapsOnTheNeck
