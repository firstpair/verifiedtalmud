import VerifiedTalmud.Catalog
/-! 114b:3, 114b:15, 114b:16. Represent the two offspring as sharing the mother and potentially differing through the father. When the paternal classification alone governs, holding the mother fixed permits different results exactly if the paternal inputs differ. Link Rav Ashi’s product rule to the five questions beginning on the next side. Index objections by the opening paragraph, grouping plowing with threshing and the follow-ups on seeds with their initial question. If every condemned act automatically barred its product, Shabbat would be included. The reply distinguishes sanctity of the day from the product. The two inferences can diverge only with the act premise in place. -/
namespace Talmud.FiveTestsOfTheProductRule
open Catalog

def paragraph3 : List String := ["התם", "זרע", "האב", "הוא", "דקא", "גרים"]
def paragraph15 : List String := ["(סימן", "שבת", "חורש", "וכלאי", "זרעים", "אותו", "ואת", "בנו", "ושילוח", "הקן):"]
def paragraph16 : List String := ["אלא", "מעתה"]
def context114bp2 : List String := ["הא", "למה", "לי", "קרא", "הא", "אתיא", "לה", "אמר", "רב", "אחדבוי", "בר", "אמי", "משום", "דאיכא", "למימר", "סוס", "בן", "סוסיא", "אחי", "פרדה", "יוכיח", "שאסור", "פרי", "עם", "פרי", "ומותר", "פרי", "עם", "האם"]
def context114bp9 : List String := ["אמר", "רב", "אשי", "מנין", "לבשר", "בחלב", "שאסור", "באכילה", "שנאמר", "(דברים", "יד,", "ג)", "לא", "תאכל", "כל", "תועבה", "כל", "שתעבתי", "לך", "הרי", "הוא", "בבל", "תאכל"]
def context114bp4 : List String := ["דהא", "פרד", "בן", "סוסיא", "אחי", "פרדה", "יוכיח", "שמותר", "פרי", "עם", "פרי", "ואסור", "פרי", "עם", "האם"]
def context115ap1 : List String := ["מעשה", "שבת", "ליתסרו", "דהא", "תיעבתי", "לך", "הוא"]
def context115ap3 : List String := ["חורש", "בשור", "ובחמור", "וחוסם", "פי", "פרה", "ודש", "בה", "ליתסרו", "דהא", "תיעבתי", "לך", "הוא"]
def context115ap5 : List String := ["כלאי", "זרעים", "ליתסרו", "דהא", "תיעבתי", "לך", "הוא", "מדגלי", "רחמנא", "גבי", "כלאי", "הכרם", "(דברים", "כב,", "ט)", "פן", "תקדש", "פן", "תוקד", "אש", "מכלל", "דכלאי", "זרעים", "שרו"]
def context115ap8 : List String := ["אותו", "ואת", "בנו", "ליתסר", "מדאסר", "רחמנא", "מחוסר", "זמן", "לגבוה", "מכלל", "דלהדיוט", "שרי"]
def context115ap9 : List String := ["שילוח", "הקן", "ליתסר", "לא", "אמרה", "תורה", "שלח", "לתקלה"]
def context115ap2 : List String := ["אמר", "קרא", "(שמות", "לא,", "יד)", "כי", "קדש", "היא", "לכם", "היא", "קדש", "ואין", "מעשיה", "קדש"]
def words : List String := paragraph3 ++ paragraph15 ++ paragraph16

inductive Challenge where
  | sabbath | plow | seed | pair | nest
  deriving DecidableEq
open Challenge
def topics := [sabbath,plow,seed,pair,nest]
def openings := [1,3,5,8,9]
def barred (act exceptionCase : Bool) := act && !exceptionCase

def inPassage (p : Person) : Bool :=
  if p = «rav-achadvoi-b-ami» then decide ((context114bp2.drop 8).take 4 = ["רב", "אחדבוי", "בר", "אמי"]) else
  if p = «rav-ashi» then decide ((context114bp9.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem paternalDifference (x y : Bool) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (context114bp4.drop 1).take 5 = ["פרד", "בן", "סוסיא", "אחי", "פרדה"] ∧
     (words.drop 0).take 6 = ["התם", "זרע", "האב", "הוא", "דקא", "גרים"]) ∧
    (((true && x) ≠ (true && y)) ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem retrieval :
    (inPassage «rav-ashi» = true ∧
     (context115ap1.drop 0).take 3 = ["מעשה", "שבת", "ליתסרו"] ∧
     (context115ap3.drop 0).take 3 = ["חורש", "בשור", "ובחמור"] ∧
     (context115ap5.drop 0).take 3 = ["כלאי", "זרעים", "ליתסרו"] ∧
     (context115ap8.drop 0).take 4 = ["אותו", "ואת", "בנו", "ליתסר"] ∧
     (context115ap9.drop 0).take 3 = ["שילוח", "הקן", "ליתסר"] ∧
     (words.drop 6).take 10 = ["(סימן", "שבת", "חורש", "וכלאי", "זרעים", "אותו", "ואת", "בנו", "ושילוח", "הקן):"]) ∧
    (topics.Nodup ∧ openings.Pairwise (· < ·) ∧ topics.zip openings = [(sabbath,1),(plow,3),(seed,5),(pair,8),(nest,9)]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem firstObjection (act : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context115ap1.drop 0).take 3 = ["מעשה", "שבת", "ליתסרו"] ∧
     (context115ap2.drop 9).take 5 = ["היא", "קדש", "ואין", "מעשיה", "קדש"] ∧
     (words.drop 16).take 2 = ["אלא", "מעתה"]) ∧
    (barred act true ≠ barred act false ↔ act = true) := by
  refine ⟨by decide, ?_⟩
  cases act <;> decide

end Talmud.FiveTestsOfTheProductRule
