import VerifiedTalmud.Catalog
/-! 86b:18–20. Model the interpretive rule here with the second restriction applied to the same class. A single restriction excludes that class. He assigns the second term a separate purpose concerning intention. The two readings exhaust the proposed assignments here. -/
namespace Talmud.TwoRestrictionsAndTheirScope
open Catalog

def paragraph18 : List String := ["מ\"ט", "דר'", "יהודה", "אמר", "לך", "(דברים", "יט,", "ה)", "ואשר", "יבא", "את", "רעהו", "ביער", "לחטוב", "עצים", "ואפי'", "סומא", "כתב", "רחמנא", "בלא", "ראות", "למעוטי"]
def paragraph19 : List String := ["ור'", "מאיר", "כתב", "רחמנא", "בלא", "ראות", "למעוטי", "וכתב", "רחמנא", "(דברים", "יט,", "ד)", "בבלי", "דעת", "למעוטי", "הוי", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות"]
def paragraph20 : List String := ["ור'", "יהודה", "ההוא", "בבלי", "דעת", "פרט", "למתכוין", "הוא", "דאתא"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev included (secondSame : Bool) := if secondSame then true else false
abbrev separatePurpose (secondSame : Bool) := !secondSame

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["דר'", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 22).take 2 = ["ור'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 7 = ["ואפי'", "סומא", "כתב", "רחמנא", "בלא", "ראות", "למעוטי"] ∧
     (words.drop 37).take 10 = ["הוי", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות"]) ∧
    (included false = false ∧ included true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 47).take 9 = ["ור'", "יהודה", "ההוא", "בבלי", "דעת", "פרט", "למתכוין", "הוא", "דאתא"]) ∧
    (separatePurpose s = true ↔ included s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoRestrictionsAndTheirScope
