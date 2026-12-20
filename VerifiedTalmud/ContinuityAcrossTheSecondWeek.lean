import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:14, 36a:15. In the alternative offered for Levi in the dispute with Rav, number days from one. A flow starting on day eight can be ongoing at days fourteen and fifteen while excluding every day used for the earlier count. Take the answer permitting clear days within the first fortnight to count. If the second week contributes nothing, even one missing first-week day defeats this count. This addresses the proposed case before Ravina recounts Rav Shemen of Sikhra’s report of Mar Zutra to Rav Ashi. -/
namespace Talmud.ContinuityAcrossTheSecondWeek
open Catalog

def paragraph14 : List String := ["ואיבעית", "אימא", "בשופעת", "והא", "ספרה", "קתני"]
def paragraph15 : List String := ["הכא", "ביולדת", "נקבה", "בזוב", "עסקינן", "דשבוע", "קמא", "פסקה", "שבוע", "בתרא", "לא", "פסקה", "וקסבר", "ימי", "לידתה", "שאין", "רואה", "בהן", "עולין", "לה", "לספירת", "זיבתה"]
def context36ap13 : List String := ["אמר", "לך", "לוי", "אנא", "דאמרי", "כתנא", "דשוין"]
def context36ap12 : List String := ["בשלמא", "לרב", "דאמר", "מעין", "אחד", "הוא", "משום", "הכי", "מטמא", "לח", "ויבש", "אלא", "ללוי", "דאמר", "שני", "מעינות", "הן", "אמאי", "מטמא", "לח", "ויבש"]
def context36ap11 : List String := ["תא", "שמע", "יולדת", "בזוב", "שספרה", "ולא", "טבלה", "וראתה", "הלכו", "ב\"ש", "לשיטתן", "ובית", "הלל", "לשיטתן"]
def context36ap16 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "אמר", "לן", "רב", "שמן", "מסכרא", "אקלע", "מר", "זוטרא", "לאתרין", "ודרש", "הילכתא", "כוותיה", "דרב", "לחומרא", "והלכתא", "כוותיה", "דלוי", "לחומרא"]
def words : List String := paragraph14 ++ paragraph15

def counted (first second : Nat) := min 7 first + min 7 second
def ongoing (day : Nat) : Prop := 7 < day

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((context36ap13.drop 0).take 3 = ["אמר", "לך", "לוי"]) else
  if p = «rav» then decide ((context36ap12.drop 1).take 5 = ["לרב", "דאמר", "מעין", "אחד", "הוא"]) else
  if p = «rav-shemen-of-sikhra» then decide ((context36ap16.drop 7).take 3 = ["רב", "שמן", "מסכרא"]) else
  if p = «mar-zutra» then decide ((context36ap16.drop 11).take 2 = ["מר", "זוטרא"]) else
  if p = «ravina-(i)» then decide ((context36ap16.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((context36ap16.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem sequence (d : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (context36ap11.drop 2).take 6 = ["יולדת", "בזוב", "שספרה", "ולא", "טבלה", "וראתה"] ∧
     (words.drop 2).take 4 = ["בשופעת", "והא", "ספרה", "קתני"]) ∧
    (counted 7 0 = 7 ∧ (d ≤ 7 → ¬ ongoing d) ∧ ongoing 14 ∧ ongoing 15) := by
  refine ⟨by decide, ?_⟩
  unfold counted ongoing
  omega

theorem requirement (n : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav-shemen-of-sikhra» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 7 = ["דשבוע", "קמא", "פסקה", "שבוע", "בתרא", "לא", "פסקה"] ∧
     (words.drop 24).take 4 = ["עולין", "לה", "לספירת", "זיבתה"]) ∧
    (n ≤ 7 → (7 ≤ counted n 0 ↔ n = 7)) := by
  refine ⟨by decide, ?_⟩
  unfold counted
  omega

end Talmud.ContinuityAcrossTheSecondWeek
