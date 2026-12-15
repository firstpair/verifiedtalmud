import VerifiedTalmud.Catalog
/-! 6a:2–3. The verse calls her second husband “another”, not the equal of the first, who put a wicked woman out of his house; so one who marries her should not take her in levirate marriage either. The flags mark a later husband and a good name. Abaye asks whether, then, she may never take levirate marriage after a second husband dies childless; the answer is that with that husband she at least kept a good name. -/
namespace Talmud.AnotherMansWife
open Catalog

def paragraph2 : List String := ["ואיכא", "דאמרי", "אמר", "רב", "יוסף", "הכתוב", "קראו", "אחר", "שאין", "בן", "זוגו", "של", "ראשון", "שזה", "הוציא", "רשעה", "מביתו", "וזה", "הכניס", "רשעה", "לתוך", "ביתו", "ואת", "אמרת", "תתיבם", "נמי", "יבומי"]
def paragraph3 : List String := ["אמר", "ליה", "אביי", "אלא", "מעתה", "נשאת", "לאחר", "ומת", "בלא", "בנים", "לא", "תתיבם", "דהכתוב", "קראו", "אחר", "גביה", "דהאי", "מיהא", "בשם", "טוב", "הוה", "קיימא"]

def words : List String := paragraph2 ++ paragraph3
abbrev yibumAllowed (marriedAgain goodName : Bool) : Bool := !marriedAgain || goodName

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 27).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 3 = ["הכתוב", "קראו", "אחר"]) ∧
    (yibumAllowed true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 42).take 7 = ["גביה", "דהאי", "מיהא", "בשם", "טוב", "הוה", "קיימא"]) ∧
    (yibumAllowed m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AnotherMansWife
