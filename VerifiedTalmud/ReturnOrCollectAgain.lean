import VerifiedTalmud.Catalog
import VerifiedTalmud.RepeatingReceiptAfterMisplacement
import VerifiedTalmud.CombiningTwoHalfMeasures
/-! 32a:1, 32a:2, 32a:3, 32a:4–5, 32a:6–7, 32a:8. Reuse the collection test for an ineffective initial receipt. Assume no independent impediment and let the remaining life blood decide availability of a fresh receipt. Begin with a proper receipt and model return to the qualified person, hand or vessel, including gathering blood spilled from the vessel. Restoration presupposes the valid initial receipt. In the unfit actor case the text specifies collection from remaining life blood. A returned vessel without that blood cannot supply this remedy. Compare a blanket refusal in advance with the eventual narrower qualification for impurity. The difference appears for the pure non-priest. Use zero for slaughter, one for receipt and then conveyance and application. The proposed all-act rule differs exactly at the initial act. Combine the preventive rule with the prior chapter boundary’s actual-contact test. An impure person who avoided contact separates the two. -/
namespace Talmud.ReturnOrCollectAgain
open Catalog

def paragraph1 : List String := ["וכולן", "שקיבלו", "את", "הדם", "חוץ", "לזמנו", "וחוץ", "למקומו", "אם", "יש", "דם", "הנפש", "יחזור", "הכשר", "ויקבל"]
def paragraph2 : List String := ["קיבל", "הכשר", "ונתן", "לפסול", "יחזיר", "לכשר", "קיבל", "בימינו", "ונתן", "לשמאלו", "יחזיר", "לימינו", "קיבל", "בכלי", "קדש", "ונתן", "לכלי", "חול", "יחזיר", "לכלי", "קדש", "נשפך", "מן", "הכלי", "על", "הרצפה", "ואספו", "כשר"]
def paragraph3 : List String := ["נתנו", "על", "גבי", "הכבש", "שלא", "כנגד", "היסוד", "נתן", "את", "הניתנין", "למטה", "למעלן", "ואת", "הניתנין", "למעלן", "למטה", "ואת", "הניתנין", "בפנים", "בחוץ", "ואת", "הניתנין", "בחוץ", "בפנים", "אם", "יש", "דם", "הנפש", "יחזור", "הכשר", "ויקבל:"]
def paragraph4 : List String := ["גמ׳", "שחטו", "דיעבד", "אין", "לכתחלה", "לא"]
def paragraph5 : List String := ["ורמינהו", "ושחט", "שחיטה", "בזר", "כשרה", "שהשחיטה", "כשרה", "בזרים", "ובנשים", "ובעבדים", "ובטמאים", "ואפילו", "בקדשי", "קדשים", "או", "אינו", "אלא", "בכהנים"]
def paragraph6 : List String := ["אמרת", "וכי", "מאין", "באתה", "מכלל", "שנאמר", "(במדבר", "יח,", "ז)", "ואתה", "ובניך", "אתך", "תשמרו", "את", "כהונתכם", "לכל", "דבר", "המזבח"]
def paragraph7 : List String := ["יכול", "אף", "בשחיטה", "ת\"ל", "(ויקרא", "א,", "ה)", "ושחט", "את", "בן", "הבקר", "לפני", "ה'", "והקריבו", "וגו'", "מקבלה", "ואילך", "מצות", "כהונה", "לימד", "על", "השחיטה", "שכשרה", "בכל", "אדם"]
def paragraph8 : List String := ["הוא", "הדין", "דאפי'", "לכתחילה", "נמי", "ומשום", "דקא", "בעי", "למיתנא", "טמאים", "דלכתחילה", "לא", "גזירה", "שמא", "יגעו", "בבשר", "תנא", "ששחטו"]
def context31bp14 : List String := ["מתני׳", "כל", "הפסולין", "ששחטו", "שחיטתן", "כשרה", "שהשחיטה", "כשרה", "בזרים", "ובנשים", "ובעבדים", "ובטמאים", "ואפילו", "בקדשי", "קדשים", "ובלבד", "שלא", "יהיו", "טמאים", "נוגעין", "בבשר", "לפיכך", "הן", "פוסלין", "במחשבה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

def restore (properAtFirst returned : Bool) := properAtFirst && returned
def mayStart (impure : Bool) := !impure

theorem freshReceipt (left : Bool) :
    ((words.drop 8).take 7 = ["אם", "יש", "דם", "הנפש", "יחזור", "הכשר", "ויקבל"]) ∧
    (RepeatingReceiptAfterMisplacement.repeatable left false false = true ↔ left = true) := by
  refine ⟨by decide, ?_⟩
  cases left <;> decide

theorem returnWhatWasReceived (r : Bool) :
    ((words.drop 19).take 2 = ["יחזיר", "לכשר"] ∧
     (words.drop 25).take 2 = ["יחזיר", "לימינו"] ∧
     (words.drop 33).take 3 = ["יחזיר", "לכלי", "קדש"] ∧
     (words.drop 41).take 2 = ["ואספו", "כשר"]) ∧
    (restore true r ≠ restore false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem wrongApplication (r left : Bool) :
    ((words.drop 44).take 3 = ["על", "גבי", "הכבש"] ∧
     (words.drop 71).take 3 = ["יחזור", "הכשר", "ויקבל:"]) ∧
    ((restore true r = true ∧ RepeatingReceiptAfterMisplacement.repeatable left false false = false) ↔ r = true ∧ left = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases left <;> decide

theorem pastTense (i : Bool) :
    ((context31bp14.drop 4).take 2 = ["שחיטתן", "כשרה"] ∧
     (words.drop 75).take 5 = ["שחטו", "דיעבד", "אין", "לכתחלה", "לא"] ∧
     (words.drop 82).take 3 = ["שחיטה", "בזר", "כשרה"]) ∧
    (mayStart i ≠ false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem boundaryOfPriesthood (step : Nat) :
    ((words.drop 110).take 3 = ["תשמרו", "את", "כהונתכם"] ∧
     (words.drop 131).take 4 = ["מקבלה", "ואילך", "מצות", "כהונה"]) ∧
    ((¬ 1 ≤ step) ↔ step = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem riskOfContact (i t : Bool) :
    ((context31bp14.drop 15).take 6 = ["ובלבד", "שלא", "יהיו", "טמאים", "נוגעין", "בבשר"] ∧
     (words.drop 150).take 3 = ["טמאים", "דלכתחילה", "לא"] ∧
     (words.drop 153).take 4 = ["גזירה", "שמא", "יגעו", "בבשר"]) ∧
    (mayStart i ≠ CombiningTwoHalfMeasures.slaughter i t ↔ i = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

end Talmud.ReturnOrCollectAgain
