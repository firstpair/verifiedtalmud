import VerifiedTalmud.Catalog
/-! 50a:1–5. Rabbah offers two accounts of Rav’s objection. The first requires definite location, the second tests whether only one residence is claimed. Consider only the two objections in these reports. -/
namespace Talmud.FourUnspecifiedCubitsOfEight
open Catalog

def paragraph1 : List String := ["אמר", "רבה", "מ\"ט", "דרב", "משום", "דלא", "מסיים", "אתריה"]
def paragraph2 : List String := ["ואיכא", "דאמרי", "אמר", "רבה", "מ\"ט", "דרב", "משום", "דקסבר", "כל", "שאינו", "בזה", "אחר", "זה", "אפילו", "בבת", "אחת", "אינו"]
def paragraph3 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דאמר", "ליקנו", "לי", "בארבע", "אמות", "מגו", "שמונה"]
def paragraph4 : List String := ["מאן", "דאמר", "משום", "דלא", "מסיים", "אתריה", "הא", "לא", "מסיים", "אתריה"]
def paragraph5 : List String := ["ומאן", "דאמר", "משום", "כל", "שאינו", "בזה", "אחר", "זה", "אפילו", "בבת", "אחת", "אינו", "האי", "כארבע", "אמות", "דמי", "דהכא", "ארבע", "אמות", "קאמר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev passes (locationTest precise single : Bool) := if locationTest then precise else single

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבה", "מ\"ט", "דרב", "משום", "דלא", "מסיים", "אתריה"] ∧
     (words.drop 16).take 9 = ["כל", "שאינו", "בזה", "אחר", "זה", "אפילו", "בבת", "אחת", "אינו"] ∧
     (words.drop 30).take 6 = ["ליקנו", "לי", "בארבע", "אמות", "מגו", "שמונה"]) ∧
    (passes true false true = false ∧ passes false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav» = true ∧
     (words.drop 42).take 4 = ["הא", "לא", "מסיים", "אתריה"] ∧
     (words.drop 62).take 4 = ["דהכא", "ארבע", "אמות", "קאמר"]) ∧
    (passes true p true = passes false p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FourUnspecifiedCubitsOfEight
