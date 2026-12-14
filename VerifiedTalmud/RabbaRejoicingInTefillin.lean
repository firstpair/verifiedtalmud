import VerifiedTalmud.Catalog
/-! 30b:20–22. The first flag marks rejoicing accompanied by awe, the second a man wearing tefillin. Where there is rejoicing there should be trembling. “I am wearing tefillin”: the tefillin supply the awe. Merriment without either was what Abaye objected to. -/
namespace Talmud.RabbaRejoicingInTefillin
open Catalog

def paragraph20 : List String := ["מאי", "וגילו", "ברעדה", "א\"ר", "אדא", "בר", "מתנא", "אמר", "רבה", "במקום", "גילה", "שם", "תהא", "רעדה"]
def paragraph21 : List String := ["אביי", "הוה", "יתיב", "קמיה", "דרבה", "חזייה", "דהוה", "קא", "בדח", "טובא", "אמר", "וגילו", "ברעדה", "כתיב"]
def paragraph22 : List String := ["א\"ל", "אנא", "תפילין", "מנחנא"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev mayRejoice (withTrembling wearingTefillin : Bool) := withTrembling || wearingTefillin

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 4).take 3 = ["אדא", "בר", "מתנא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 7).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((words.drop 14).take 2 = ["אביי", "הוה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 5 = ["במקום", "גילה", "שם", "תהא", "רעדה"]) ∧
    (mayRejoice true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 29).take 3 = ["אנא", "תפילין", "מנחנא"]) ∧
    (mayRejoice w true = true ∧ mayRejoice false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RabbaRejoicingInTefillin
