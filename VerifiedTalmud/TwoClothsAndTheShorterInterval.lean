import VerifiedTalmud.Catalog
/-! 5a:12–16. Compare the initial inference, the two post-event cloths, and the alternative pair required by the Sages. The arguments from haste and concealment are addressed separately. Only the last pairing requires a prior check while withholding the stated effect from it. The question continues on 5b. Under the reply applying the rule to both limits, measure whole hours backwards. The new interval is strictly shorter just when the check is more recent than both cutoffs. -/
namespace Talmud.TwoClothsAndTheShorterInterval
open Catalog

def paragraph12 : List String := ["תנן", "המשמשת", "בעדים", "הרי", "זו", "כפקידה", "מאי", "לאו", "חד", "לפני", "תשמיש", "וחד", "לאחר", "תשמיש", "לא", "אידי", "ואידי", "לאחר", "תשמיש", "ואחד", "לו", "ואחד", "לה", "כדתנן", "דרך", "בנות", "ישראל", "משמשות", "בשני", "עדים", "אחד", "לו", "ואחד", "לה"]
def paragraph13 : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "חד", "לפני", "תשמיש", "וחד", "לאחר", "תשמיש", "איצטריך", "סד\"א", "מתוך", "שמהומה", "לביתה", "לא", "בדקה", "שפיר", "קמ\"ל", "הרי", "זו", "כפקידה", "אלא", "אי", "אמרת", "אידי", "ואידי", "לאחר", "תשמיש", "פשיטא"]
def paragraph14 : List String := ["מהו", "דתימא", "שמא", "תראה", "טפת", "דם", "כחרדל", "ותחפנה", "שכבת", "זרע", "קמ\"ל"]
def paragraph15 : List String := ["ואיבעית", "אימא", "שתי", "בדיקות", "אצרכוה", "רבנן", "חד", "לפני", "תשמיש", "וחד", "לאחר", "תשמיש", "וכי", "קתני", "הרי", "זו", "כפקיד'", "אלאחר", "תשמיש", "והא", "המשמשת", "קתני", "תני", "ומשמשת"]
def paragraph16 : List String := ["ממעטת", "על", "יד", "מעת", "לעת", "השתא", "מעת", "לעת", "ממעטת"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context5bp1 : List String := ["מפקידה", "לפקידה", "מיבעיא"]
def context5bp2 : List String := ["מהו", "דתימא", "מעת", "לעת", "חשו", "בה", "רבנן", "לפסידא", "דטהרות", "אבל", "מפקידה", "לפקידה", "לא", "קמ\"ל"]
inductive Pairing where
  | beforeAndAfter | twoAfter | requiredPair
  deriving DecidableEq
def beforePresent (p : Pairing) := p != .twoAfter
def countsBefore (p : Pairing) := p == .beforeAndAfter
def interval (sinceLast sinceCheck : Nat) := min 24 (min sinceLast sinceCheck)

theorem textualCase (p : Pairing) :
    ((words.drop 1).take 5 = ["המשמשת", "בעדים", "הרי", "זו", "כפקידה"] ∧
     (words.drop 8).take 6 = ["חד", "לפני", "תשמיש", "וחד", "לאחר", "תשמיש"] ∧
     (words.drop 15).take 8 = ["אידי", "ואידי", "לאחר", "תשמיש", "ואחד", "לו", "ואחד", "לה"] ∧
     (words.drop 47).take 3 = ["מתוך", "שמהומה", "לביתה"] ∧
     (words.drop 72).take 3 = ["ותחפנה", "שכבת", "זרע"] ∧
     (words.drop 78).take 4 = ["שתי", "בדיקות", "אצרכוה", "רבנן"] ∧
     (words.drop 93).take 2 = ["אלאחר", "תשמיש"]) ∧
    ((beforePresent p = true ∧ countsBefore p = false) ↔ p = .requiredPair) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (previous check : Nat) :
    ((words.drop 100).take 5 = ["ממעטת", "על", "יד", "מעת", "לעת"] ∧
     (words.drop 105).take 4 = ["השתא", "מעת", "לעת", "ממעטת"]) ∧
    (((context5bp1.drop 0).take 3 = ["מפקידה", "לפקידה", "מיבעיא"] ∧ (context5bp2.drop 2).take 12 = ["מעת", "לעת", "חשו", "בה", "רבנן", "לפסידא", "דטהרות", "אבל", "מפקידה", "לפקידה", "לא", "קמ\"ל"]) ∧ (interval previous check < min 24 previous ↔ check < 24 ∧ check < previous)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold interval
  omega

end Talmud.TwoClothsAndTheShorterInterval
