import VerifiedTalmud.Catalog
/-! 54a:23–26. The value 1 marks use of “he has uncovered his father’s nakedness” for a verbal analogy (Rabbi Yehuda), 2 its use for the punishment after the father’s death (the Rabbis). The flag marks Rabbi Yehuda’s view. Abaye notes that Rabbi Yehuda disagrees in a baraita. Rav Sheisha son of Rav Idi: “she is your mother” makes her like his mother who is his father’s wife. The flags mark his mother and his father’s wife. -/
namespace Talmud.PunishmentAfterTheFathersDeath
open Catalog

def paragraph23 : List String := ["אמר", "אביי", "פליג", "בברייתא"]
def paragraph24 : List String := ["ורבנן", "עונש", "דאשת", "אביו", "לאחר", "מיתה", "מנא", "להו", "בשלמא", "רבי", "יהודה", "מייתי", "לה", "בגזרה", "שוה", "אלא", "רבנן", "מנא", "להו"]
def paragraph25 : List String := ["אמרי", "לך", "ההוא", "ערות", "אביו", "גלה", "דמפיק", "לה", "רבי", "יהודה", "לגזירה", "שוה", "מפקי", "ליה", "אינהו", "לעונש", "דאשת", "אביו", "לאחר", "מיתה"]
def paragraph26 : List String := ["ורבנן", "עונש", "לאמו", "שאינה", "אשת", "אביו", "מנא", "להו", "אמר", "רב", "שישא", "בריה", "דרב", "אידי", "אמר", "קרא", "אמך", "היא", "עשאה", "הכתוב", "לאמו", "שאינה", "אשת", "אביו", "כאמו", "שהיא", "אשת", "אביו:"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26
abbrev verseRole (yehudaView : Bool) : Nat := if yehudaView then 1 else 2
abbrev punishedAsMother (isMother fathersWife : Bool) := isMother || fathersWife

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "פליג"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 4 = ["בשלמא", "רבי", "יהודה", "מייתי"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 51).take 6 = ["אמר", "רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 25).take 10 = ["ההוא", "ערות", "אביו", "גלה", "דמפיק", "לה", "רבי", "יהודה", "לגזירה", "שוה"]) ∧
    (verseRole y + (if y then 1 else 0) = 2) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 61).take 7 = ["עשאה", "הכתוב", "לאמו", "שאינה", "אשת", "אביו", "כאמו"]) ∧
    (punishedAsMother true w = true ∧ punishedAsMother false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PunishmentAfterTheFathersDeath
