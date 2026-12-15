import VerifiedTalmud.Catalog
/-! 27a:8–9. The first flag says caravans are common, the second that two men of the same name are known there. On either version Rabba (bar Naḥmani) upheld it: in the soaking place caravans are rare, at the flax market no two such names were known. The first flag says the husband admits that he wrote it, the second that it is returned to the wife. When he admits it goes to her; when he does not it is returned to neither. -/
namespace Talmud.BillFoundInThePumbeditaFlaxHouse
open Catalog

def paragraph8 : List String := ["עבד", "רבה", "עובדא", "בההוא", "גיטא", "דאישתכח", "בי", "כיתנא", "בפומבדיתא", "כשמעתיה", "איכא", "דאמרי", "בדוכתא", "היכא", "דתרו", "כיתנא", "ואף", "על", "גב", "דהוחזקו", "דלא", "שכיחן", "שיירתא", "ואיכא", "דאמרי", "בדוכתא", "דמזבני", "כיתנא", "והוא", "שלא", "הוחזקו", "ושכיחן", "שיירות"]
def paragraph9 : List String := ["רבי", "זירא", "רמי", "מתני'", "אברייתא", "ומשני", "תנן", "המביא", "גט", "ואבד", "הימנו", "אם", "מצאו", "לאלתר", "כשר", "ואם", "לאו", "פסול", "ורמינהו", "מצא", "גט", "אשה", "בשוק", "בזמן", "שהבעל", "מודה", "יחזיר", "לאשה", "אין", "הבעל", "מודה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה", "הא"]

def words : List String := paragraph8 ++ paragraph9
abbrev foundBillValid (caravansCommon twoSameNames : Bool) : Bool := !(caravansCommon && twoSameNames)
abbrev returnTo (husbandAdmits toWife : Bool) : Bool := husbandAdmits && toWife

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["עבד", "רבה", "עובדא"]) else
  if p = «rav-zera» then decide ((words.drop 33).take 3 = ["רבי", "זירא", "רמי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 28).take 5 = ["והוא", "שלא", "הוחזקו", "ושכיחן", "שיירות"]) ∧
    (foundBillValid false t = true ∧ foundBillValid true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 56).take 5 = ["בזמן", "שהבעל", "מודה", "יחזיר", "לאשה"]) ∧
    (returnTo true true = true ∧ returnTo false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BillFoundInThePumbeditaFlaxHouse
