import VerifiedTalmud.Catalog
/-! 46b:16–17. The first flag selects Rabban Yoḥanan ben Zakkai’s reply rather than Ben Bukhri’s testimony; the second marks a priest who gives the half-shekel. Rabba cites the mishna for his view on the two loaves. A priest who does not contribute sins. -/
namespace Talmud.BenBukhriAndTheHalfShekel
open Catalog

def paragraph16 : List String := ["אמר", "רבה", "מנא", "אמינא", "לה", "דתנן", "א\"ר", "יהודה", "העיד", "בן", "בוכרי", "ביבנה", "כל", "כהן", "ששוקל", "אינו", "חוטא"]
def paragraph17 : List String := ["אמר", "לו", "רבן", "יוחנן", "בן", "זכאי", "לא", "כי", "אלא", "כל", "כהן", "שאינו", "שוקל", "חוטא", "אלא", "שהכהנים", "דורשין", "מקרא", "זה", "לעצמן"]

def words : List String := paragraph16 ++ paragraph17
abbrev sins (yohananView contributes : Bool) : Bool := yohananView && !contributes

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 22).take 1 = ["זכאי"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 12).take 5 = ["כל", "כהן", "ששוקל", "אינו", "חוטא"]) ∧
    (sins b true = false ∧ sins false c = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 26).take 5 = ["כל", "כהן", "שאינו", "שוקל", "חוטא"]) ∧
    (sins true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BenBukhriAndTheHalfShekel
