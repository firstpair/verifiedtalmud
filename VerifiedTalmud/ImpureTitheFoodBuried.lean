import VerifiedTalmud.Catalog
/-! 53b:2–4. The flags follow Rabbi Yehuda, record food bought with tithe money, and mark it impure. Such food must be buried. Rava’s rule on the city walls then makes the Gemara read “left Jerusalem” as walls that fell. -/
namespace Talmud.ImpureTitheFoodBuried
open Catalog

def paragraph2 : List String := ["אלא", "בלקוח", "בכסף", "מעשר", "שני", "לקוח", "בכסף", "מעשר", "נמי", "ליפרקיה", "דתנן", "הלקוח", "בכסף", "מעשר", "שני", "שנטמא", "יפדה", "כרבי", "יהודה", "דאמר", "יקבר"]
def paragraph3 : List String := ["אי", "רבי", "יהודה", "מאי", "איריא", "יצא", "אפילו", "לא", "יצא", "נמי", "אלא", "לעולם", "בטהור", "ומאי", "יצא", "דנפול", "מחיצות"]
def paragraph4 : List String := ["והאמר", "רבא", "מחיצה", "לאכול", "דאורייתא", "מחיצות", "לקלוט", "דרבנן", "וכי", "גזרו", "רבנן", "כי", "איתנהו", "למחיצות", "כי", "ליתנהו", "למחיצות", "לא", "גזרו", "רבנן", "לא", "פלוג", "רבנן", "בין", "איתנהו", "למחיצות", "בין", "ליתנהו", "למחיצות"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayRedeem (yehudaView boughtWithTitheMoney impure : Bool) := !(yehudaView && boughtWithTitheMoney && impure)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["יהודה", "דאמר", "יקבר"]) else
  if p = «rava» then decide ((words.drop 38).take 2 = ["והאמר", "רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["הלקוח", "בכסף", "מעשר", "שני", "שנטמא", "יפדה"]) ∧
    (mayRedeem false true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 2 = ["דאמר", "יקבר"]) ∧
    (mayRedeem true true true = false ∧ mayRedeem true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureTitheFoodBuried
