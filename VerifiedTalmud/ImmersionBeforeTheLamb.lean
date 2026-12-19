import VerifiedTalmud.Catalog
/-! 90b:11, 90b:13–14, 90b:15–17, 90b:24–26, 90b:27. Read the same day with sunset assured. Whether this is an instance of slaughter before immersion depends on whether immersion has already occurred. For a zav who saw three discharges allow an assured but pending offering. This extends the sunset case to a pending act, while an unsecured act still fails the test. Rank full impurity two and residual impurity one. Downward closure would imply permission in the latter case. The subsequent reply questions that ranking when another party must act. Immersion after day seven still leaves a sunset. Count the nights on which eating is possible by the preceding day of slaughter. Read the opening noun with the list and proviso over the page. For a group containing one such member require another, reliable eater. -/
namespace Talmud.ImmersionBeforeTheLamb
open Catalog

def paragraph11 : List String := ["תנן", "זב", "שראה", "שתי", "ראיות", "שוחטין", "עליו", "בשביעי", "מאי", "לאו", "דלא", "טביל", "ושמע", "מינה", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]
def paragraph13 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "סיפא", "ראה", "שלש", "ראיות", "שוחטין", "עליו", "בשמיני", "אי", "אמרת", "בשלמא", "זב", "שראה", "שתי", "ראיות", "שוחטין", "עליו", "בשביעי", "דטביל", "איצטריך"]
def paragraph14 : List String := ["סד\"א", "ראה", "שתי", "ראיות", "בשביעי", "הוא", "דלא", "מחוסר", "מעשה", "אבל", "ראה", "שלש", "בשמיני", "דמחוסר", "מעשה", "מחוסר", "כפרה", "לא", "קמ\"ל", "דאע\"ג", "דמחוסר", "כפרה", "שוחטין", "וזורקין", "עילויה"]
def paragraph15 : List String := ["אלא", "אי", "אמרת", "ראה", "שתי", "ראיות", "בשביעי", "דלא", "טביל", "ראה", "שלש", "בשמיני", "למה", "לי"]
def paragraph16 : List String := ["השתא", "יש", "לומר", "ראה", "שתי", "ראיות", "בשביעי", "דלא", "טביל", "דטמא", "מעליא", "הוא", "שחטינן", "וזרקינן", "עילויה", "ראה", "שלש", "בשמיני", "דטביל", "ליה", "בשביעי", "דקלישא", "טומאה", "לא", "כ\"ש", "דשחטינן", "וזרקינן", "עילויה"]
def paragraph17 : List String := ["אלא", "לאו", "ש\"מ", "ראה", "שתי", "ראיות", "בשביעי", "דשחטינן", "עילויה", "דטביל"]
def paragraph24 : List String := ["פשיטא", "השתא", "ומה", "זבה", "דמיחסרא", "כפרה", "שוחטין", "וזורקין", "עליה", "בשמיני", "נדה", "דלא", "מיחסרא", "כפרה", "צריכה", "למימר", "דשחטינן", "וזרקינן", "עלה"]
def paragraph25 : List String := ["נדה", "איצטריכא", "ליה", "הא", "קא", "משמע", "לן", "בשמיני", "אין", "בשביעי", "לא", "כדתניא", "כל", "חייבי", "טבילות", "טבילתן", "ביום", "נדה", "ויולדת", "טבילתן", "בלילה"]
def paragraph26 : List String := ["דתניא", "יכול", "תהא", "טובלת", "מבעוד", "יום", "תלמוד", "לומר", "(ויקרא", "טו,", "יט)", "שבעת", "ימים", "תהיה", "בנדתה", "תהא", "בנדתה", "כל", "שבעה", "ויולדת", "איתקש", "לנדה:"]
def paragraph27 : List String := ["מתני׳", "האונן"]

def words : List String := paragraph11 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27
def context90bp2 : List String := ["לרב", "מאי", "שנא", "טבול", "יום", "דחזי", "לאורתא", "טמא", "שרץ", "נמי", "חזי", "לאורתא", "מחוסר", "טבילה"]
def context90bp12 : List String := ["לא", "דטביל", "אי", "טביל", "מאי", "קמ\"ל", "הא", "קמ\"ל", "דאע\"ג", "דמחוסר", "הערב", "השמש", "קמ\"ל", "דשמשא", "ממילא", "ערבא"]
def context90bp18 : List String := ["לא", "לעולם", "אימא", "לך", "דלא", "טביל", "ואיצטריך", "ס\"ד", "אמינא", "בשביעי", "הוא", "דבידו", "לתקן"]
def context90bp22 : List String := ["רבינא", "אמר", "נדה", "תנא", "קמיה", "והנדה", "שוחטין", "עליה", "בשביעי"]
def context91ap1 : List String := ["והמפקח", "את", "הגל", "וכן", "מי", "שהבטיחוהו", "להוציאו", "מבית", "האסורים", "והחולה", "והזקן", "שהן", "יכולין", "לאכול", "כזית", "שוחטין", "עליהן"]
def context91ap2 : List String := ["על", "כולם", "אין", "שוחטין", "עליהן", "בפני", "עצמן", "שמא", "יביאו", "את", "הפסח", "לידי", "פסול"]
def ready (immersed guaranteed : Bool) := immersed && guaranteed
def weaker (canOfferAt : Nat → Bool) := ∀ s t, t ≤ s → canOfferAt s = true → canOfferAt t = true
def nightReady (day : Nat) := decide (7 < day)
def mixed (risk reliable : Nat) := decide (0 < risk + reliable) && decide (0 < reliable)
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context90bp2.drop 0).take 5 = ["לרב", "מאי", "שנא", "טבול", "יום"]) else
  if p = «ravina-(i)» then decide ((context90bp22.drop 0).take 3 = ["רבינא", "אמר", "נדה"]) else
  false

theorem impurityQuestion (immersed : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 7 = ["שוחטין", "עליו", "בשביעי", "מאי", "לאו", "דלא", "טביל"]) ∧
    (((context90bp12.drop 0).take 2 = ["לא", "דטביל"]) ∧ (ready immersed true = immersed)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases immersed <;> decide

theorem differentRemainders  :
    ((words.drop 24).take 6 = ["ראה", "שלש", "ראיות", "שוחטין", "עליו", "בשמיני"] ∧
     (words.drop 61).take 6 = ["דאע\"ג", "דמחוסר", "כפרה", "שוחטין", "וזורקין", "עילויה"]) ∧
    (ready true true ≠ ready true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem redundancyArgument (allow : Nat → Bool) :
    ((words.drop 76).take 5 = ["ראה", "שלש", "בשמיני", "למה", "לי"] ∧
     (words.drop 102).take 2 = ["דקלישא", "טומאה"] ∧
     (words.drop 116).take 3 = ["דשחטינן", "עילויה", "דטביל"]) ∧
    (((context90bp18.drop 0).take 6 = ["לא", "לעולם", "אימא", "לך", "דלא", "טביל"]) ∧ (weaker allow → allow 2 = true → allow 1 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  exact fun h => h 2 1 (by decide)

theorem firstNight  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 129).take 4 = ["נדה", "דלא", "מיחסרא", "כפרה"] ∧
     (words.drop 145).take 4 = ["בשמיני", "אין", "בשביעי", "לא"] ∧
     (words.drop 174).take 4 = ["תהא", "בנדתה", "כל", "שבעה"]) ∧
    (nightReady 7 = false ∧ nightReady 8 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem mournerWithOthers (n : Nat) :
    ((words.drop 182).take 1 = ["האונן"]) ∧
    (((context91ap1.drop 15).take 2 = ["שוחטין", "עליהן"] ∧ (context91ap2.drop 2).take 5 = ["אין", "שוחטין", "עליהן", "בפני", "עצמן"]) ∧ (mixed 1 n = true ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [mixed] <;> omega

end Talmud.ImmersionBeforeTheLamb
