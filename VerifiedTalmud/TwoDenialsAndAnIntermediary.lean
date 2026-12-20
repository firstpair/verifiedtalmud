import VerifiedTalmud.Catalog
/-! 40b:5, 40b:6. With no explicit claim of personal delivery the earlier assertion still leaves room for acquisition through another. Once delivery to the recipient is asserted directly the denial has the stated force. Keep the identical test for possible indirect acquisition. The subsequent fruit question distinguishes a personal admission from a denial on behalf of a predecessor. Model holding fruit aside in the latter case as the reconciliation of Rav Ḥisda and Rabba. -/
namespace Talmud.TwoDenialsAndAnIntermediary
open Catalog

def paragraph5 : List String := ["ת\"ר", "האומר", "עשיתי", "פלוני", "עבדי", "בן", "חורין", "והוא", "אומר", "לא", "עשאני", "חיישינן", "שמא", "זיכה", "לו", "ע\"י", "אחר", "כתבתי", "ונתתי", "לו", "והוא", "אומר", "לא", "כתב", "לי", "ולא", "נתן", "לי", "הודאת", "בעל", "דין", "כמאה", "עדים", "דמי"]
def paragraph6 : List String := ["האומר", "נתתי", "שדה", "פלונית", "לפלוני", "והוא", "אומר", "לא", "נתן", "לי", "חיישינן", "שמא", "זיכה", "לו", "ע\"י", "אחר", "כתבתי", "ונתתי", "לו", "והוא", "אומר", "לא", "כתב", "ולא", "נתן", "לי", "הודאת", "בעל", "דין", "כמאה", "עדים", "דמי"]
def context40bp7 : List String := ["מי", "אוכל", "פירות", "רב", "חסדא", "אמר", "נותן", "אוכל", "פירות", "ורבה", "אמר", "משלשין", "את", "הפירות"]
def context40bp8 : List String := ["ולא", "פליגי", "הא", "באבא", "הא", "בברא:"]
def words : List String := paragraph5 ++ paragraph6

def routeOpen (personalDelivery denied : Bool) := !denied || !personalDelivery
def escrow (heir generalDenial : Bool) := heir && generalDenial

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context40bp7.drop 3).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((context40bp7.drop 9).take 2 = ["ורבה", "אמר"]) else
  false

theorem freedom (d : Bool) :
    ((words.drop 2).take 5 = ["עשיתי", "פלוני", "עבדי", "בן", "חורין"] ∧
     (words.drop 12).take 5 = ["שמא", "זיכה", "לו", "ע\"י", "אחר"] ∧
     (words.drop 17).take 3 = ["כתבתי", "ונתתי", "לו"] ∧
     (words.drop 28).take 6 = ["הודאת", "בעל", "דין", "כמאה", "עדים", "דמי"]) ∧
    ((routeOpen false d ≠ routeOpen true d ↔ d = true) ∧ routeOpen false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem field (heir broad : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (context40bp8.drop 2).take 4 = ["הא", "באבא", "הא", "בברא:"] ∧
     (words.drop 35).take 4 = ["נתתי", "שדה", "פלונית", "לפלוני"] ∧
     (words.drop 45).take 5 = ["שמא", "זיכה", "לו", "ע\"י", "אחר"] ∧
     (words.drop 60).take 6 = ["הודאת", "בעל", "דין", "כמאה", "עדים", "דמי"]) ∧
    (routeOpen false true ≠ routeOpen true true ∧ (escrow heir broad = true ↔ heir = true ∧ broad = true)) := by
  refine ⟨by decide, ?_⟩
  cases heir <;> cases broad <;> decide

end Talmud.TwoDenialsAndAnIntermediary
