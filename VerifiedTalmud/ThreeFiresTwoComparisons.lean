import VerifiedTalmud.Catalog
/-! 45b:3–11. The additional arrangement on the day and the outer incense arrangement are distinct premises. For extending the outer source to the lamp, compare using that same site with choosing a nearby one. The perpetual-fire wording supplies the missing choice. An altar alone could suggest the inner altar. An exact facing requirement would lose the side positions. The combined description picks the partly aligned outer altar as a whole, as completed at 46a. -/
namespace Talmud.ThreeFiresTwoComparisons
open Catalog

def paragraph3 : List String := ["דכולי", "עלמא", "מיהת", "מוסיפין", "בו", "ביום", "אית", "להו", "מנא", "להו", "נפקא", "להו", "(ויקרא", "ו,", "ה)", "מוהאש", "ואפילו", "למאן", "דלא", "דריש", "וא\"ו", "וא\"ו", "ה\"א", "דריש"]
def paragraph4 : List String := ["אש", "תמיד", "למאי", "אתא", "מבעי", "ליה", "לכדתניא", "(ויקרא", "ו,", "ו)", "אש", "תמיד", "תוקד", "על", "המזבח", "לא", "תכבה", "לימד", "על", "מערכה", "שניה", "של", "קטורת", "שלא", "תהא", "אלא", "על", "המזבח", "החיצון"]
def paragraph5 : List String := ["אש", "מחתה", "ומנורה", "מניין", "ודין", "הוא", "נאמרה", "אש", "בקטורת", "ונאמרה", "אש", "במחתה", "ומנורה", "מה", "להלן", "על", "מזבח", "החיצון", "אף", "כאן", "על", "המזבח", "החיצון"]
def paragraph6 : List String := ["או", "כלך", "לדרך", "זו", "נאמרה", "אש", "בקטורת", "ונאמרה", "אש", "במחתה", "ומנורה", "מה", "להלן", "בסמוך", "לו", "אף", "מחתה", "ומנורה", "בסמוך", "לו"]
def paragraph7 : List String := ["ת\"ל", "אש", "תמיד", "תוקד", "על", "המזבח", "לא", "תכבה", "אש", "תמיד", "שאמרתי", "לך", "לא", "תהא", "אלא", "בראשו", "של", "מזבח", "החיצון"]
def paragraph8 : List String := ["למדנו", "אש", "למנורה", "אש", "למחתה", "מניין", "ודין", "הוא", "נאמרה", "אש", "במחתה", "ונאמרה", "אש", "במנורה", "מה", "להלן", "על", "גבי", "מזבח", "החיצון", "אף", "כאן", "על", "מזבח", "החיצון"]
def paragraph9 : List String := ["או", "כלך", "לדרך", "זו", "נאמרה", "אש", "בקטורת", "ונאמרה", "אש", "במחתה", "מה", "להלן", "בסמוך", "לו", "אף", "כאן", "בסמוך", "לו"]
def paragraph10 : List String := ["תלמוד", "לומר", "(ויקרא", "טז,", "יב)", "ולקח", "מלא", "המחתה", "גחלי", "אש", "מעל", "המזבח", "מלפני", "ה'", "איזהו", "מזבח", "שמקצתו", "לפני", "ה'", "ואין", "כולו", "לפני", "ה'", "הוי", "אומר", "זה", "מזבח", "החיצון"]
def paragraph11 : List String := ["ואיצטריך", "למיכתב", "מעל", "המזבח", "ואיצטריך", "למיכתב", "מלפני", "ה'", "דאי", "כתב", "רחמנא", "מעל", "המזבח", "הוה", "אמינא", "מאי", "מזבח", "מזבח", "פנימי", "כתב", "רחמנא", "מלפני", "ה'", "ואי", "כתב", "רחמנא", "מלפני", "ה'", "הוה", "אמינא", "דוקא", "מלפני", "ה'"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context46ap1 : List String := ["אבל", "מהאי", "גיסא", "ומהאי", "גיסא", "אימא", "לא", "צריכא"]
def source (sameSite nearbyOuter : Bool) := sameSite || nearbyOuter
inductive Position where
  | inside | aligned | side
  deriving DecidableEq
def fromOuter (p : Position) := p != .inside
def directlyBefore (p : Position) := p == .aligned

theorem textualCase (close : Bool) :
    ((words.drop 0).take 6 = ["דכולי", "עלמא", "מיהת", "מוסיפין", "בו", "ביום"] ∧
     (words.drop 15).take 1 = ["מוהאש"] ∧
     (words.drop 41).take 12 = ["לימד", "על", "מערכה", "שניה", "של", "קטורת", "שלא", "תהא", "אלא", "על", "המזבח", "החיצון"] ∧
     (words.drop 53).take 4 = ["אש", "מחתה", "ומנורה", "מניין"] ∧
     (words.drop 66).take 5 = ["מה", "להלן", "על", "מזבח", "החיצון"] ∧
     (words.drop 87).take 4 = ["מה", "להלן", "בסמוך", "לו"] ∧
     (words.drop 104).take 11 = ["אש", "תמיד", "שאמרתי", "לך", "לא", "תהא", "אלא", "בראשו", "של", "מזבח", "החיצון"]) ∧
    (source true close = true ∧ (source true close ≠ source false close ↔ close = false)) := by
  refine ⟨by decide, ?_⟩
  cases close <;> decide

theorem consequence (p : Position) :
    ((words.drop 115).take 6 = ["למדנו", "אש", "למנורה", "אש", "למחתה", "מניין"] ∧
     (words.drop 129).take 6 = ["מה", "להלן", "על", "גבי", "מזבח", "החיצון"] ∧
     (words.drop 150).take 4 = ["מה", "להלן", "בסמוך", "לו"] ∧
     (words.drop 173).take 8 = ["מזבח", "שמקצתו", "לפני", "ה'", "ואין", "כולו", "לפני", "ה'"] ∧
     (words.drop 201).take 4 = ["מאי", "מזבח", "מזבח", "פנימי"] ∧
     (words.drop 216).take 3 = ["דוקא", "מלפני", "ה'"]) ∧
    (((context46ap1.drop 0).take 8 = ["אבל", "מהאי", "גיסא", "ומהאי", "גיסא", "אימא", "לא", "צריכא"]) ∧ ((fromOuter p = true ∧ directlyBefore p = false ↔ p = .side) ∧ (fromOuter p = false ↔ p = .inside))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThreeFiresTwoComparisons
