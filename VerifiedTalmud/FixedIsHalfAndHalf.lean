import VerifiedTalmud.Catalog
/-! 15a:9–12. The first flag marks meat taken from a fixed shop and the second a majority of kosher shops. Taken from the shop, the doubt is forbidden even though nine sell kosher meat; meat found outside follows the majority. The first flag marks the private domain and the second that the fixed case counts as half and half. In the public domain the doubt is pure; were the majority decisive it would be impure. -/
namespace Talmud.FixedIsHalfAndHalf
open Catalog

def paragraph9 : List String := ["גופא", "א\"ר", "זירא", "כל", "קבוע", "כמחצה", "על", "מחצה", "דמי", "בין", "לקולא", "בין", "לחומרא"]
def paragraph10 : List String := ["מנא", "ליה", "לר'", "זירא", "הא", "אילימא", "מתשע", "חנויות", "כולן", "מוכרות", "בשר", "שחוטה", "ואחת", "בשר", "נבלה", "ולקח", "מאחת", "מהן", "ואינו", "יודע", "מאיזה", "מהן", "לקח", "ספיקו", "אסור", "ובנמצא", "הלך", "אחר", "הרוב", "התם", "לחומרא"]
def paragraph11 : List String := ["אלא", "מתשעה", "צפרדעים", "ושרץ", "אחד", "ביניהם", "ונגע", "באחד", "מהן", "ואינו", "יודע", "באיזה", "מהן", "נגע", "ספיקו", "טמא", "התם", "נמי", "לחומרא"]
def paragraph12 : List String := ["אלא", "מתשעה", "שרצים", "וצפרדע", "אחד", "ביניהם", "ונגע", "באחד", "מהן", "ואינו", "יודע", "באיזה", "מהן", "נגע", "ברה\"י", "ספיקו", "טמא", "ברשות", "הרבי'", "ספיקו", "טהור"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev doubtForbidden (fromFixed majorityKosher : Bool) := fromFixed || !majorityKosher
abbrev doubtImpure (privateDomain fixedHalf : Bool) := privateDomain || !fixedHalf

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 3 = ["זירא", "כל", "קבוע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 28).take 10 = ["ולקח", "מאחת", "מהן", "ואינו", "יודע", "מאיזה", "מהן", "לקח", "ספיקו", "אסור"]) ∧
    (doubtForbidden true m = true ∧ doubtForbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 65).take 4 = ["שרצים", "וצפרדע", "אחד", "ביניהם"]) ∧
    (doubtImpure p true = p ∧ doubtImpure false false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FixedIsHalfAndHalf
