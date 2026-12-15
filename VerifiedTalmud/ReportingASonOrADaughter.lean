import VerifiedTalmud.Catalog
/-! 141b:1–3. First flag: a son was born; second: a daughter. He promised a maneh for news of a son and a maneh for a daughter; for twins he still receives one maneh, and for a stillbirth nothing. First flag: the gift is to a fetus; second: the child is already born. One who transfers property to a fetus does not effect acquisition. -/
namespace Talmud.ReportingASonOrADaughter
open Catalog

def paragraph1 : List String := ["דתניא", "המבשרני", "במה", "נפטר", "רחמה", "של", "אשתי", "אם", "זכר", "יטול", "מנה", "ילדה", "זכר", "נוטל", "מנה", "אם", "נקבה", "מנה", "ילדה", "נקבה", "נוטל", "מנה", "ילדה", "זכר", "ונקבה", "אין", "לו", "אלא", "מנה"]
def paragraph2 : List String := ["והא", "זכר", "ונקבה", "לא", "אמר", "דאמר", "נמי", "אם", "זכר", "ונקבה", "נמי", "יטול", "מנה", "אלא", "למעוטי", "מאי", "למעוטי", "נפל"]
def paragraph3 : List String := ["ההוא", "דאמר", "לה", "לדביתהו", "נכסי", "להאי", "דמעברת", "אמר", "רב", "הונא", "הוי", "מזכה", "לעובר", "והמזכה", "לעובר", "לא", "קנה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev reward (male female : Bool) : Nat := if male || female then 100 else 0
abbrev acquires (toFetus alreadyBorn : Bool) : Bool := !toFetus || alreadyBorn

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 54).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 22).take 7 = ["ילדה", "זכר", "ונקבה", "אין", "לו", "אלא", "מנה"]) ∧
    (reward true false = 100 ∧ reward false true = 100 ∧ reward true true = 100 ∧ reward false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 57).take 7 = ["הוי", "מזכה", "לעובר", "והמזכה", "לעובר", "לא", "קנה"]) ∧
    (acquires true false = false ∧ acquires false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ReportingASonOrADaughter
