import VerifiedTalmud.Catalog
/-! 5b:3–4, 5b:5, 5b:6–9, 5b:10, 5b:11, 5b:12–14. Represent joining by a minimum of two stitches in the example. Among positive counts only one falls below that requirement. In the reply, combine the three processing requirements and distinguish their conjunction from an independent verbal analogy supplied by the same word. Compare the thirteen covenants, the penalty for omission and the daily schedule. Each precedent has a different combination of these features. For distinct candidates compare the penalty for omission and the altar requirement. Only the outer pair, circumcision and the daily offering, lacks either shared feature. The common feature before Sinai depends on identifying the wilderness offering with the daily offering. Test both readings. The first reading supposes slaughter or cooking. The answer substitutes driving an animal, preventing the example from establishing a severe override. -/
namespace Talmud.FromStitchesToThreePrecedents
open Catalog

def paragraph3 : List String := ["א\"כ", "לימא", "קרא", "לא", "תלבש", "שעטנז", "צמר", "ופשתים", "יחדו", "ל\"ל", "ש\"מ", "לאפנויי"]
def paragraph4 : List String := ["ואכתי", "מיבעי", "ליה", "לתוכף", "שתי", "תכיפות", "חיבור", "ותכיפה", "אחת", "אינו", "חיבור", "א\"כ", "לכתוב", "רחמנא", "לא", "תלבש", "צמר", "ופשתים", "יחדו", "שעטנז", "ל\"ל", "ש\"מ", "לאפנויי"]
def paragraph5 : List String := ["ואכתי", "מיבעי", "ליה", "עד", "שיהא", "שוע", "טווי", "ונוז", "אלא", "כולה", "משעטנז", "נפקא"]
def paragraph6 : List String := ["אשכחן", "דאתי", "עשה", "ודחי", "לא", "תעשה", "גרידא", "לא", "תעשה", "שיש", "בו", "כרת", "היכא", "אשכחן", "דדחי", "דאיצטריך", "עליה", "למיסרה"]
def paragraph7 : List String := ["וכי", "תימא", "נילף", "ממילה", "מה", "למילה", "שכן", "נכרתו", "עליה", "שלש", "עשרה", "בריתות"]
def paragraph8 : List String := ["מפסח", "מה", "לפסח", "שכן", "כרת"]
def paragraph9 : List String := ["מתמיד", "מה", "לתמיד", "שכן", "תדיר"]
def paragraph10 : List String := ["מחדא", "לא", "אתיא", "תיתי", "מתרתי", "מהי", "תיתי", "ממילה", "ופסח", "שכן", "כרת", "מפסח", "ותמיד", "שכן", "צורך", "גבוה"]
def paragraph11 : List String := ["ממילה", "ותמיד", "שכן", "ישנו", "לפני", "הדבור", "ואליבא", "דמ\"ד", "עולה", "שהקריבו", "ישראל", "במדבר", "עולת", "תמיד", "הוה", "ומכולהו", "נמי", "שכן", "ישנן", "לפני", "הדבור"]
def paragraph12 : List String := ["אלא", "איצטריך", "סד\"א", "תיתי", "מכבוד", "אב", "ואם"]
def paragraph13 : List String := ["דתניא", "יכול", "יהא", "כבוד", "אב", "ואם", "דוחה", "שבת", "ת\"ל", "(ויקרא", "יט,", "ג)", "איש", "אמו", "ואביו", "תיראו", "ואת", "שבתותי", "תשמורו", "כולכם", "חייבין", "בכבודי"]
def paragraph14 : List String := ["מאי", "לאו", "דאמר", "ליה", "שחוט", "לי", "בשל", "לי", "וטעמא", "דכתב", "רחמנא", "את", "שבתותי", "תשמורו", "הא", "לאו", "הכי", "דחי", "לא"]
def context6ap1 : List String := ["לאו", "דמחמר", "ואפי'", "הכי", "לא", "דחי"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

inductive Duty where
  | circumcision | passover | daily
  deriving DecidableEq
def exceptional (d : Duty) :=
  (decide (d = .circumcision), decide (d ≠ .daily), decide (d = .daily))
def beforeSinai (dailyEarly : Bool) : Duty → Bool
  | .daily => dailyEarly
  | _ => true
def penalty (d : Duty) := decide (d ≠ .daily)
def altar (d : Duty) := decide (d ≠ .circumcision)

theorem sewingThreshold (n : Nat) :
    ((words.drop 8).take 2 = ["יחדו", "ל\"ל"] ∧
     (words.drop 15).take 8 = ["לתוכף", "שתי", "תכיפות", "חיבור", "ותכיפה", "אחת", "אינו", "חיבור"]) ∧
    (0 < n → (¬ 2 ≤ n ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem twoUses (smooth spun joined : Bool) :
    ((words.drop 38).take 5 = ["עד", "שיהא", "שוע", "טווי", "ונוז"]) ∧
    ((smooth && spun && joined) = false ↔ smooth = false ∨ spun = false ∨ joined = false) := by
  refine ⟨by decide, ?_⟩
  cases smooth <;> cases spun <;> cases joined <;> decide

theorem onePrecedent (x y : Duty) :
    ((words.drop 54).take 5 = ["לא", "תעשה", "שיש", "בו", "כרת"] ∧
     (words.drop 74).take 3 = ["שלש", "עשרה", "בריתות"] ∧
     (words.drop 78).take 4 = ["מה", "לפסח", "שכן", "כרת"] ∧
     (words.drop 83).take 4 = ["מה", "לתמיד", "שכן", "תדיר"]) ∧
    (exceptional x = exceptional y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem twoPrecedents (x y : Duty) :
    ((words.drop 94).take 9 = ["ממילה", "ופסח", "שכן", "כרת", "מפסח", "ותמיד", "שכן", "צורך", "גבוה"]) ∧
    (x ≠ y → ((penalty x && penalty y) = false ∧ (altar x && altar y) = false ↔ (x = .circumcision ∧ y = .daily) ∨ (x = .daily ∧ y = .circumcision))) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem allThree (early : Bool) :
    ((words.drop 118).take 6 = ["ומכולהו", "נמי", "שכן", "ישנן", "לפני", "הדבור"]) ∧
    (([Duty.circumcision,.passover,.daily].all (beforeSinai early)) = early) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

theorem serviceToParents (request severe : Bool) :
    ((context6ap1.drop 0).take 2 = ["לאו", "דמחמר"] ∧
     (words.drop 127).take 4 = ["תיתי", "מכבוד", "אב", "ואם"] ∧
     (words.drop 150).take 3 = ["כולכם", "חייבין", "בכבודי"] ∧
     (words.drop 157).take 4 = ["שחוט", "לי", "בשל", "לי"]) ∧
    ((request && severe) ≠ request ↔ request = true ∧ severe = false) := by
  refine ⟨by decide, ?_⟩
  cases request <;> cases severe <;> decide

end Talmud.FromStitchesToThreePrecedents
