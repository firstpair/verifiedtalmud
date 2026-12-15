import VerifiedTalmud.Catalog
/-! 98a:7–8. First flag: the man is haughty; second: strangers would accept him. A haughty man is not accepted even at home, whatever others think; a modest man is accepted by his household wherever he is accepted at all. Plain רב מרי is taken as the catalog’s rav-mari-b-rachel, whose entry carries that spelling. First flag: he wears the cloak of a Torah scholar; second: he is a scholar. One who dresses as a scholar and is not one is not admitted. -/
namespace Talmud.ProudManNotAcceptedAtHome
open Catalog

def paragraph7 : List String := ["אמר", "רב", "מרי", "האי", "מאן", "דיהיר", "אפילו", "אאינשי", "ביתיה", "לא", "מיקבל", "שנא'", "(חבקוק", "ב,", "ה)", "גבר", "יהיר", "ולא", "ינוה", "מאי", "ולא", "ינוה", "בנוה", "שלו"]
def paragraph8 : List String := ["א\"ר", "יהודה", "אמר", "רב", "כל", "המתגאה", "בטלית", "של", "ת\"ח", "ואינו", "ת\"ח", "אין", "מכניסין", "אותו", "במחיצתו", "של", "הקב\"ה", "כתיב", "הכא", "ולא", "ינוה", "וכתיב", "התם", "(שמות", "טו,", "יג)", "אל", "נוה", "קדשך"]

def words : List String := paragraph7 ++ paragraph8
abbrev accepted (haughty strangersAccept : Bool) : Bool := !haughty && strangersAccept
abbrev admitted (wearsScholarCloak isScholar : Bool) : Bool := !wearsScholarCloak || isScholar

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "מרי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 8 = ["האי", "מאן", "דיהיר", "אפילו", "אאינשי", "ביתיה", "לא", "מיקבל"]) ∧
    (accepted true h = false ∧ accepted false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 7 = ["כל", "המתגאה", "בטלית", "של", "ת\"ח", "ואינו", "ת\"ח"]) ∧
    (admitted true s = s ∧ admitted false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProudManNotAcceptedAtHome
