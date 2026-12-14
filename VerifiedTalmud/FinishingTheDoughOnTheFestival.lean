import VerifiedTalmud.Catalog
/-! 11b:12–13. The first flag marks Rabbi Yehuda’s view, the second that he began during the festival. Rabbi Yehuda says he may finish; the Rabbis say he may not. They permitted the end only because of the beginning: he must have begun. -/
namespace Talmud.FinishingTheDoughOnTheFestival
open Catalog

def paragraph12 : List String := ["פותח", "את", "חביתו", "נמי", "תנינא", "הפותח", "את", "חביתו", "ומתחיל", "בעיסתו", "על", "גב", "הרגל", "רבי", "יהודה", "אומר", "יגמור", "וחכמים", "אומרים", "לא", "יגמור"]
def paragraph13 : List String := ["מהו", "דתימא", "טומאת", "עם", "הארץ", "ברגל", "כטהרה", "שויוה", "רבנן", "ואף", "על", "גב", "דלא", "התחיל", "נמי", "קמ\"ל", "התירו", "סופן", "משום", "תחלתן", "התחיל", "אין", "לא", "התחיל", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayFinish (yehudaView started : Bool) : Bool := yehudaView && started

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 8 = ["רבי", "יהודה", "אומר", "יגמור", "וחכמים", "אומרים", "לא", "יגמור"]) ∧
    (mayFinish true true = true ∧ mayFinish false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 5 = ["התחיל", "אין", "לא", "התחיל", "לא"]) ∧
    (mayFinish y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.FinishingTheDoughOnTheFestival
