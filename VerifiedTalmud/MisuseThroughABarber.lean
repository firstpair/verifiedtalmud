import VerifiedTalmud.Catalog
/-! 48a:12–13. The first flag says the barber is a gentile; the second that the payer has pulled the item. With a Jewish barber the misuse waits for pulling. The first flag says money was paid; the second that the produce was pulled. Rav Naḥman holds that by Torah law money acquires, as Levi’s baraita confirms. -/
namespace Talmud.MisuseThroughABarber
open Catalog

def paragraph12 : List String := ["תניא", "נמי", "הכי", "נתנה", "לספר", "או", "לספן", "או", "לכל", "בעלי", "אומנות", "לא", "מעל", "עד", "דמשך", "קשיין", "אהדדי", "אלא", "לאו", "ש\"מ", "כאן", "בספר", "נכרי", "כאן", "בספר", "ישראל", "ש\"מ"]
def paragraph13 : List String := ["וכן", "אמר", "רב", "נחמן", "דבר", "תורה", "מעות", "קונות", "ובדקה", "לוי", "במתניתיה", "ואשכח", "נתנה", "לסיטון", "מעל"]

def words : List String := paragraph12 ++ paragraph13
abbrev misused (gentileBarber pulled : Bool) : Bool := gentileBarber || pulled
abbrev acquiredByTorahLaw (paid pulled : Bool) : Bool := paid || pulled

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 27).take 4 = ["וכן", "אמר", "רב", "נחמן"]) else
  if p = «levi-b-sisi» then decide ((words.drop 35).take 2 = ["ובדקה", "לוי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 20).take 6 = ["כאן", "בספר", "נכרי", "כאן", "בספר", "ישראל"]) ∧
    (misused false p = p ∧ misused true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 31).take 4 = ["דבר", "תורה", "מעות", "קונות"]) ∧
    (acquiredByTorahLaw true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MisuseThroughABarber
