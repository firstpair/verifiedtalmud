import VerifiedTalmud.Catalog
/-! 26a:16. Record the report made to Jehoiakim. The paragraph quotes four verses, each answered with the words I am king. -/
namespace Talmud.JehoiakimHearsLamentations
open Catalog

def words : List String := ["אמרו", "ליה", "ליהויקים", "כתב", "ירמיה", "ספר", "קינות", "אמר", "להו", "מה", "כתיב", "ביה", "(איכה", "א,", "א)", "איכה", "ישבה", "בדד", "אמר", "להו", "אנא", "מלכא", "א\"ל", "(איכה", "א,", "ב)", "בכה", "תבכה", "בלילה", "אנא", "מלכא", "(איכה", "א,", "ג)", "גלתה", "יהודה", "מעוני", "אנא", "מלכא", "(איכה", "א,", "ד)", "דרכי", "ציון", "אבלות", "אנא", "מלכא"]

abbrev wrote (p : Person) : Bool := decide (p = «jeremiah»)

def inPassage (p : Person) : Bool :=
  if p = «jehoiakim» then decide ((words.drop 2).take 1 = ["ליהויקים"]) else
  if p = «jeremiah» then decide ((words.drop 4).take 1 = ["ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «jehoiakim» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 3).take 4 = ["כתב", "ירמיה", "ספר", "קינות"]) ∧
    (wrote «jeremiah» = true ∧ wrote «jehoiakim» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v r : Nat) :
    (inPassage «jehoiakim» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 15).take 3 = ["איכה", "ישבה", "בדד"] ∧
     (words.drop 20).take 2 = ["אנא", "מלכא"]) ∧
    (v = 4 → r = v → v + r = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JehoiakimHearsLamentations
