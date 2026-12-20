import VerifiedTalmud.Catalog
/-! 15b:4–5, 15b:6–7, 15b:13, 15b:14–15. Use half-olive units for two portions of the same prohibited kind. A rule that separates them for all purposes loses exactly the pair of halves at the threshold. For sprinkling combine half meat and half fat when both are for the altar, as in a burnt offering. Compare only the two specified half portions. For the proposed explanation set the first item’s designation to teruma. Adding that designation to first fruits gives a common category. It leaves the wider mishna to cover combinations outside the simple argument. Consider the two classes of carcass with each portion individually insufficient. Rav allows mixing for impurity, and Levi extends it to eating. Equal half amounts here normalize to each purpose’s own threshold. -/
namespace Talmud.WhenHalfMeasuresCombine
open Catalog

def paragraph4 : List String := ["קתני", "בעולה", "אין", "בשלמים", "לא", "בשלמא", "להעלותן", "בחוץ", "עולה", "דכליל", "היא", "מצטרפין", "שלמים", "לא", "מצטרפין", "אלא", "לחייב", "עליהן", "משום", "פיגול", "ונותר", "וטמא", "שלמים", "אמאי", "לא", "מחייב"]
def paragraph5 : List String := ["והתנן", "כל", "הפיגולים", "מצטרפין", "זה", "עם", "זה", "וכל", "הנותרות", "מצטרפות", "זו", "עם", "זו"]
def paragraph6 : List String := ["אלא", "אימא", "עולה", "ואימוריה", "מצטרפין", "זה", "עם", "זה", "לכזית", "ליזרק", "עליהן", "את", "הדם"]
def paragraph7 : List String := ["וכיון", "דמצטרפין", "ליזרק", "את", "הדם", "חייב", "וכו'"]
def paragraph13 : List String := ["גבי", "ביכורים", "נמי", "איקרו", "תרומה", "דתניא", "(דברים", "יב,", "יז)", "ותרומת", "ידך", "אלו", "ביכורים", "אבל", "אינך", "לא", "צריכא:"]
def paragraph14 : List String := ["מתני׳", "כל", "הנבילות", "מצטרפין", "זו", "עם", "זו", "וכל", "השקצים", "מצטרפין", "זה", "עם", "זה:"]
def paragraph15 : List String := ["גמ׳", "אמר", "רב"]
def context15bp8 : List String := ["ומאן", "קתני", "לה", "רבי", "יהושע", "היא", "דתניא", "רבי", "יהושע", "אומר", "כל", "הזבחים", "שבתורה", "שנשתייר", "מהן", "כזית", "בשר", "וכזית", "חלב", "זורק", "את", "הדם", "כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "אינו", "זורק", "את", "הדם"]
def context16ap1 : List String := ["לא", "שנו", "אלא", "לענין", "טומאה", "אבל", "לענין", "אכילה", "טהורין", "בפני", "עצמן", "וטמאים", "בפני", "עצמן", "ולוי", "אמר", "אפילו", "לאכילה", "נמי", "מצטרפין"]
def context15bp9 : List String := ["ובעולה", "אפילו", "כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "זורק", "את", "הדם", "מפני", "שכולה", "כליל", "ובמנחה", "אפילו", "כולה", "קיימת", "לא", "יזרוק"]
def context15bp11 : List String := ["מתני׳", "התרומה", "ותרומת", "מעשר", "ותרומת", "מעשר", "של", "דמאי", "והחלה", "והביכורים", "מצטרפין", "זה", "עם", "זה", "לאסור", "ולחייב", "עליהן", "את", "החומש", "כל", "הפיגולים", "מצטרפין", "זה", "עם", "זה", "וכל", "הנותרים", "מצטרפין", "זה", "עם", "זה:"]
def context15bp12 : List String := ["גמ׳", "מאי", "טעמא", "כולהו", "איקרו", "תרומה", "גבי", "חלה", "כתיב", "(במדבר", "טו,", "כ)", "ראשית", "עריסותיכם", "חלה", "תרימו", "תרומה"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph13 ++ paragraph14 ++ paragraph15

def threshold (joint : Bool) (a b : Nat) :=
  2 ≤ a ∨ 2 ≤ b ∨ (joint = true ∧ 2 ≤ a+b)
def shared (first second : Bool) := first && second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context15bp8.drop 7).take 3 = ["רבי", "יהושע", "אומר"]) else
  if p = «rav» then decide ((words.drop 90).take 2 = ["אמר", "רב"]) else
  if p = «levi-b-sisi» then decide ((context16ap1.drop 14).take 2 = ["ולוי", "אמר"]) else
  false

theorem purpose (a b : Nat) :
    ((words.drop 22).take 4 = ["שלמים", "אמאי", "לא", "מחייב"] ∧
     (words.drop 27).take 12 = ["כל", "הפיגולים", "מצטרפין", "זה", "עם", "זה", "וכל", "הנותרות", "מצטרפות", "זו", "עם", "זו"]) ∧
    (threshold true a b ∧ ¬ threshold false a b ↔ a = 1 ∧ b = 1) := by
  refine ⟨by decide, ?_⟩
  simp [threshold] <;> omega

theorem altar (m f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context15bp8.drop 22).take 10 = ["כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "אינו", "זורק", "את", "הדם"] ∧
     (context15bp9.drop 0).take 11 = ["ובעולה", "אפילו", "כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "זורק", "את", "הדם"] ∧
     (words.drop 41).take 11 = ["עולה", "ואימוריה", "מצטרפין", "זה", "עם", "זה", "לכזית", "ליזרק", "עליהן", "את", "הדם"] ∧
     (words.drop 52).take 5 = ["וכיון", "דמצטרפין", "ליזרק", "את", "הדם"]) ∧
    (threshold (shared m f) 1 1 ↔ m = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> simp [threshold, shared]

theorem name (b : Bool) :
    ((context15bp11.drop 8).take 6 = ["והחלה", "והביכורים", "מצטרפין", "זה", "עם", "זה"] ∧
     (context15bp12.drop 3).take 3 = ["כולהו", "איקרו", "תרומה"] ∧
     (words.drop 68).take 8 = ["ותרומת", "ידך", "אלו", "ביכורים", "אבל", "אינך", "לא", "צריכא:"]) ∧
    (shared true b ≠ shared false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem carcasses (impurity : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (context16ap1.drop 2).take 12 = ["אלא", "לענין", "טומאה", "אבל", "לענין", "אכילה", "טהורין", "בפני", "עצמן", "וטמאים", "בפני", "עצמן"] ∧
     (words.drop 77).take 6 = ["כל", "הנבילות", "מצטרפין", "זו", "עם", "זו"] ∧
     (words.drop 90).take 2 = ["אמר", "רב"]) ∧
    (¬ threshold impurity 1 1 ∧ threshold true 1 1 ↔ impurity = false) := by
  refine ⟨by decide, ?_⟩
  cases impurity <;> simp [threshold]

end Talmud.WhenHalfMeasuresCombine
