import VerifiedTalmud.Catalog
/-! 51a:4–5. The first flag marks a seller, the second that the time has not yet passed. Rav Naḥman limits the time rule to a buyer. A buyer holds the goods and can show them anywhere; a seller learns of his error only when he meets a sale like his own. -/
namespace Talmud.SellerMayAlwaysRetract
open Catalog

def paragraph4 : List String := ["אושפזיכניה", "דרמי", "בר", "חמא", "זבין", "חמרא", "וטעה", "אשכחיה", "דהוה", "עציב", "א\"ל", "אמאי", "עציבת", "א\"ל", "זביני", "חמרא", "וטעאי", "א\"ל", "זיל", "הדר", "בך", "אמר", "ליה", "הא", "שהאי", "לי", "יותר", "מכדי", "שאראה", "לתגר", "או", "לקרובי", "שדריה", "לקמיה", "דרב", "נחמן", "א\"ל", "לא", "שנו", "אלא", "לוקח", "אבל", "מוכר", "לעולם", "חוזר"]
def paragraph5 : List String := ["מאי", "טעמא", "לוקח", "מקחו", "בידו", "כל", "היכא", "דאזיל", "מחוי", "ליה", "ואמרי", "ליה", "אי", "טעה", "אי", "לא", "טעה", "מוכר", "דלא", "נקט", "מקחיה", "בידיה", "עד", "דמיתרמי", "ליה", "זבינתא", "כזבינתיה", "וידע", "אי", "טעה", "ואי", "לא", "טעה"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayRetract (seller withinTime : Bool) := seller || withinTime
abbrev canCheck (holdsGoods metSimilarSale : Bool) := holdsGoods || metSimilarSale

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["דרמי", "בר", "חמא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 34).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 37).take 8 = ["לא", "שנו", "אלא", "לוקח", "אבל", "מוכר", "לעולם", "חוזר"]) ∧
    (mayRetract true w = true ∧ (mayRetract false w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 47).take 3 = ["לוקח", "מקחו", "בידו"]) ∧
    (canCheck true m = true ∧ (canCheck false m = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SellerMayAlwaysRetract
