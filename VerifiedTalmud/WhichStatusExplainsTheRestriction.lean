import VerifiedTalmud.Catalog
/-! 72a:10, 72a:18, 72a:19. Use the baraita offered against Rav Huna. Model the priest’s own uncertain barrier separately from the assumed independent eligibility of the listed dependents. Compare Abaye’s distinction between cases with Rava’s explanation of the uncertainty. A rule excluding for uncertainty also excludes for certainty, avoiding the apparent inversion. Record the textual positions for the listed categories. Rabbi Elazar son of Shimon limits the daylight requirement to the appointed time in this comparison. -/
namespace Talmud.WhichStatusExplainsTheRestriction
open Catalog

def paragraph10 : List String := ["מיתיבי", "טומטום", "אין", "אוכל", "בתרומה", "נשיו", "ועבדיו", "אוכלין", "משוך", "ונולד", "כשהוא", "מהול", "הרי", "אלו", "אוכלים", "אנדרוגינוס", "אוכל", "בתרומה", "ואין", "אוכל", "בקדשים", "טומטום", "אינו", "אוכל", "לא", "בתרומה", "ולא", "בקדשים"]
def paragraph18 : List String := ["השתא", "ספק", "ערל", "לא", "אכיל", "ודאי", "ערל", "אכיל", "מה", "טעם", "קאמר", "מה", "טעם", "טומטום", "אינו", "אוכל", "בתרומה", "מפני", "שספק", "ערל", "הוא", "וערל", "אינו", "אוכל", "לא", "בתרומה", "ולא", "בקדשים"]
def paragraph19 : List String := ["לימא", "כתנאי", "משוך", "(ונולד", "כשהוא", "מהול)", "וגר", "שנתגייר", "כשהוא", "מהול", "וקטן", "שעבר", "זמנו", "ושאר", "כל", "הנימולים", "לאיתויי", "מי", "שיש", "לו", "שתי", "ערלות", "אינן", "נימולין", "אלא", "ביום", "רבי", "אלעזר", "בר", "שמעון", "אומר", "בזמנו"]
def context72ap11 : List String := ["קתני", "מיהת", "משוך", "ונולד", "כשהוא", "מהול", "הרי", "אלו", "אוכלין", "תיובתא", "דרב", "הונא", "תיובתא"]
def context72ap16 : List String := ["ת\"ש", "טומטום", "אינו", "אוכל", "לא", "בתרומה", "ולא", "בקדשים", "בשלמא", "לאביי", "תנא", "רישא", "ערל", "ודאי", "וקתני", "סיפא", "ספק", "ערל"]
def context72ap17 : List String := ["אלא", "לרבא", "טומטום", "דסיפא", "ל\"ל", "מאי", "טומטום", "ערל"]
def context72bp1 : List String := ["אין", "נימולין", "אלא", "ביום", "שלא", "בזמנו", "נימולין", "ביום", "ובלילה", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "משוך", "דאורייתא", "ומר", "סבר", "משוך", "דרבנן"]
def words : List String := paragraph10 ++ paragraph18 ++ paragraph19

def eats (certainBarrier possibleBarrier : Bool) := !(certainBarrier || possibleBarrier)
def allowedTime (limited onTime daylight : Bool) := daylight || (limited && !onTime)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context72ap11.drop 9).take 3 = ["תיובתא", "דרב", "הונא"]) else
  if p = «abaye» then decide ((context72ap16.drop 9).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((context72ap17.drop 1).take 1 = ["לרבא"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 82).take 4 = ["רבי", "אלעזר", "בר", "שמעון"]) else
  false

theorem differentRecipients (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 1).take 7 = ["טומטום", "אין", "אוכל", "בתרומה", "נשיו", "ועבדיו", "אוכלין"] ∧
     (words.drop 8).take 7 = ["משוך", "ונולד", "כשהוא", "מהול", "הרי", "אלו", "אוכלים"]) ∧
    (eats false s ≠ eats false false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem reasonForRepetition (s c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 10 = ["מה", "טעם", "טומטום", "אינו", "אוכל", "בתרומה", "מפני", "שספק", "ערל", "הוא"]) ∧
    (eats true s = false ∧ (eats c true = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem timingDifference (onTime day : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (context72bp1.drop 4).take 5 = ["שלא", "בזמנו", "נימולין", "ביום", "ובלילה"] ∧
     (words.drop 78).take 10 = ["אינן", "נימולין", "אלא", "ביום", "רבי", "אלעזר", "בר", "שמעון", "אומר", "בזמנו"]) ∧
    (allowedTime false onTime day ≠ allowedTime true onTime day ↔ onTime = false ∧ day = false) := by
  refine ⟨by decide, ?_⟩
  cases onTime <;> cases day <;> decide

end Talmud.WhichStatusExplainsTheRestriction
