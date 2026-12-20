import VerifiedTalmud.Catalog
/-! 22a:4, 22a:8–9, 22a:12. Assume rescue remains possible and no express renunciation. Failure to pursue is evidence of despair in the difficult rescue case alone. Rava interprets the case for Abaye. The agent had authority but chose superior produce without specific instructions. The owner’s phrase endorses that choice only if still better produce was available. The continuation distinguishes the special timing rule for water. Compare a welcome while wet with later pleasure. This case by itself cannot settle every question of retroactive consent. -/
namespace Talmud.ThreeTestsOfPresentConsent
open Catalog

def paragraph4 : List String := ["אי", "הכי", "אימא", "סיפא", "אם", "היו", "הבעלים", "מרדפין", "אחריהם", "חייב", "להחזיר", "אי", "ביכולין", "להציל", "מאי", "אריא", "מרדפין", "אפילו", "אין", "מרדפין", "נמי", "הכא", "במאי", "עסקינן", "ביכולין", "להציל", "על", "ידי", "הדחק", "מרדפין", "לא", "אייאוש", "אין", "מרדפין", "אייאושי", "מיאש"]
def paragraph8 : List String := ["ה\"נ", "מסתברא", "דאי", "ס\"ד", "דלא", "שוויה", "שליח", "מי", "הויא", "תרומתו", "תרומה", "והא", "אתם", "(במדבר", "יח,", "כח)", "גם", "אתם", "אמר", "רחמנא", "לרבות", "שלוחכם", "מה", "אתם", "לדעתכם", "אף", "שלוחכם", "לדעתכם"]
def paragraph9 : List String := ["אלא", "הכא", "במאי", "עסקינן", "כגון", "דשויה", "שליח", "וא\"ל", "זיל", "תרום", "ולא", "א\"ל", "תרום", "מהני", "וסתמיה", "דבעל", "הבית", "כי", "תרום", "מבינונית", "הוא", "תרום", "ואזל", "איהו", "ותרם", "מיפות", "ובא", "בעל", "הבית", "ומצאו", "וא\"ל", "כלך", "אצל", "יפות", "אם", "נמצאו", "יפות", "מהן", "תרומתו", "תרומה", "ואם", "לאו", "אין", "תרומתו", "תרומה"]
def paragraph12 : List String := ["תא", "שמע", "עודהו", "הטל", "עליהן", "ושמח", "הרי", "זה", "(ויקרא", "יא,", "לח)", "בכי", "יותן", "נגבו", "אף", "על", "פי", "ששמח"]
def context22ap7 : List String := ["וכי", "נמצאו", "יפות", "מהן", "תרומתו", "תרומה", "אמאי", "בעידנא", "דתרם", "הא", "לא", "הוה", "ידע", "תרגמה", "רבא", "אליבא", "דאביי", "דשויה", "שליח"]
def context22ap3 : List String := ["ת\"ש", "שטף", "נהר", "קוריו", "עציו", "ואבניו", "ונתנו", "בתוך", "שדה", "חבירו", "הרי", "אלו", "שלו", "מפני", "שנתיאשו", "הבעלים", "טעמא", "דנתיאשו", "הבעלים", "הא", "סתמא", "לא", "הכא", "במאי", "עסקינן", "כשיכול", "להציל"]
def context22bp1 : List String := ["אינן", "בכי", "יותן"]
def context22bp2 : List String := ["טעמא", "מאי", "לאו", "משום", "דלא", "אמרינן", "כיון", "דאיגלאי", "מילתא", "דהשתא", "ניחא", "ליה", "מעיקרא", "נמי", "ניחא", "ליה", "שאני", "התם", "דכתיב", "כי", "יתן", "עד", "שיתן"]
def words : List String := paragraph4 ++ paragraph8 ++ paragraph9 ++ paragraph12

def noDespair (difficult pursuing : Bool) := !difficult || pursuing
def validated (authorized betterAvailable : Bool) := authorized && betterAvailable
def welcomed (stillWet pleased : Bool) := stillWet && pleased

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context22ap7.drop 13).take 2 = ["תרגמה", "רבא"]) else
  if p = «abaye» then decide ((context22ap7.drop 15).take 2 = ["אליבא", "דאביי"]) else
  false

theorem pursuit (difficult pursuing : Bool) :
    ((context22ap3.drop 1).take 5 = ["שטף", "נהר", "קוריו", "עציו", "ואבניו"] ∧
     (words.drop 24).take 5 = ["ביכולין", "להציל", "על", "ידי", "הדחק"] ∧
     (words.drop 29).take 7 = ["מרדפין", "לא", "אייאוש", "אין", "מרדפין", "אייאושי", "מיאש"]) ∧
    ((noDespair difficult true ≠ noDespair difficult false ↔ difficult = true) ∧ noDespair false pursuing = true) := by
  refine ⟨by decide, ?_⟩
  cases difficult <;> cases pursuing <;> decide

theorem agent (appointed better : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 58).take 6 = ["מה", "אתם", "לדעתכם", "אף", "שלוחכם", "לדעתכם"] ∧
     (words.drop 98).take 11 = ["אם", "נמצאו", "יפות", "מהן", "תרומתו", "תרומה", "ואם", "לאו", "אין", "תרומתו", "תרומה"]) ∧
    ((validated appointed better = true ↔ appointed = true ∧ better = true) ∧ validated false true = false) := by
  refine ⟨by decide, ?_⟩
  cases appointed <;> cases better <;> decide

theorem dew (pleased : Bool) :
    ((context22bp1.drop 0).take 3 = ["אינן", "בכי", "יותן"] ∧
     (context22bp2.drop 21).take 2 = ["עד", "שיתן"] ∧
     (words.drop 111).take 4 = ["עודהו", "הטל", "עליהן", "ושמח"] ∧
     (words.drop 122).take 5 = ["נגבו", "אף", "על", "פי", "ששמח"]) ∧
    ((welcomed true pleased ≠ welcomed false pleased ↔ pleased = true) ∧ welcomed false pleased = false) := by
  refine ⟨by decide, ?_⟩
  cases pleased <;> decide

end Talmud.ThreeTestsOfPresentConsent
