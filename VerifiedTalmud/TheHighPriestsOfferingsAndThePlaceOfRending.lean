import VerifiedTalmud.Catalog
/-! 73a:6–7. Follow the aligned reading of the first two bull descriptions as one offering. Compare the error offering, Yom Kippur bull and daily tenth. The flags denote the relevant occasions. With no offering occasion active, the two roles still differ in the location of the tear. Assume a case requiring rending. -/
namespace Talmud.TheHighPriestsOfferingsAndThePlaceOfRending
open Catalog

def paragraph6 : List String := ["דתניא", "דברים", "שבין", "כהן", "גדול", "לכהן", "הדיוט", "פר", "כהן", "משיח", "ופר", "הבא", "על", "כל", "המצות", "ופר", "יום", "הכפורים", "ועשירית", "האיפה"]
def paragraph7 : List String := ["לא", "פורע", "ולא", "פורם", "אבל", "פורם", "הוא", "מלמטה", "וההדיוט", "מלמעלה", "ואין", "מטמא", "לקרוביו", "ומצווה", "על", "הבתולה", "ומוזהר", "על", "האלמנה", "ומחזיר", "את", "הרוצח"]

def words : List String := paragraph6 ++ paragraph7
abbrev duties1545 (high error day daily : Bool) := [high && error,high && day,high && daily]
abbrev rendsBelow1545 (high : Bool) := high

theorem textualCase (h : Bool) :
    ((words.drop 7).take 13 = ["פר", "כהן", "משיח", "ופר", "הבא", "על", "כל", "המצות", "ופר", "יום", "הכפורים", "ועשירית", "האיפה"]) ∧
    (duties1545 h true true true = [true,true,true] ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 1).take 6 = ["דברים", "שבין", "כהן", "גדול", "לכהן", "הדיוט"] ∧
     (words.drop 24).take 6 = ["אבל", "פורם", "הוא", "מלמטה", "וההדיוט", "מלמעלה"]) ∧
    (duties1545 h false false false = duties1545 (!h) false false false ∧ rendsBelow1545 h ≠ rendsBelow1545 (!h)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheHighPriestsOfferingsAndThePlaceOfRending
