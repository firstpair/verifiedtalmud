import VerifiedTalmud.Catalog
/-! 57b:9–19. Check identical generalization rules in the double-payment, unpaid and paid keeper passages, including identical full exclusion lists for the two keepers. Apply legal mobility, intrinsic value and ordinary ownership. Removing a unit from each fourfold or fivefold total also gives the rejected three or four. On the wording of the cited mishna, the two components select the treasurers and townspeople. Only the second branch calls for replacement by the town. This poses the question about sacred items before the ensuing explanations. -/
namespace Talmud.RepeatedExclusionsAndTheTownShekels
open Catalog

def paragraph9 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "דבר", "המטלטל", "וגופו", "ממון", "אף", "כל", "דבר", "המטלטל", "וגופו", "ממון"]
def paragraph10 : List String := ["יצאו", "קרקעות", "שאינן", "מטלטלין", "יצאו", "עבדים", "שהוקשו", "לקרקעות", "יצאו", "שטרות", "שאע\"פ", "שמטלטלין", "אין", "גופן", "ממון", "הקדשות", "אמר", "קרא", "(שמות", "כב,", "ו)", "רעהו", "רעהו", "ולא", "הקדש:"]
def paragraph11 : List String := ["ולא", "תשלומי", "ד'", "וה'", "(וכו'):", "מאי", "טעמא", "תשלומי", "ד'", "וה'", "אמר", "רחמנא", "ולא", "תשלומי", "שלשה", "וארבעה:"]
def paragraph12 : List String := ["שומר", "חנם", "אינו", "נשבע", "(וכו'):", "מנהני", "מילי", "דת\"ר", "(שמות", "כב,", "ו)", "כי", "יתן", "איש", "אל", "רעהו", "כלל", "כסף", "או", "כלים", "פרט", "(וגונב", "מבית", "האיש)", "חזר", "וכלל"]
def paragraph13 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "דבר", "המטלטל", "וגופו", "ממון", "אף", "כל", "דבר", "המטלטל", "וגופו", "ממון"]
def paragraph14 : List String := ["יצאו", "קרקעות", "שאינן", "מטלטלין", "יצאו", "עבדים", "שהוקשו", "לקרקעות", "יצאו", "שטרות", "שאע\"פ", "שמטלטלין", "אין", "גופן", "ממון", "הקדשות", "אמר", "קרא", "רעהו", "רעהו", "ולא", "של", "הקדש:"]
def paragraph15 : List String := ["נושא", "שכר", "אינו", "משלם", "(וכו'):", "מנהני", "מילי", "דת\"ר", "(שמות", "כב,", "ו)", "כי", "יתן", "איש", "אל", "רעהו", "כלל", "חמור", "או", "שור", "או", "שה", "פרט", "וכל", "בהמה", "לשמור", "חזר", "וכלל"]
def paragraph16 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "דבר", "המטלטל", "וגופו", "ממון", "אף", "כל", "דבר", "המטלטל", "וגופו", "ממון"]
def paragraph17 : List String := ["יצאו", "קרקעות", "שאינן", "מטלטלין", "יצאו", "עבדים", "שהוקשו", "לקרקעות", "יצאו", "שטרות", "שאע\"פ", "שמטלטלין", "אין", "גופן", "ממון", "הקדשות", "אמר", "קרא", "רעהו", "רעהו", "ולא", "של", "הקדש:"]
def paragraph18 : List String := ["שומר", "חנם", "אינו", "נשבע", "וכו':", "ורמינהו", "בני", "העיר", "ששלחו", "את", "שקליהן", "ונגנבו", "או", "שאבדו"]
def paragraph19 : List String := ["אם", "משנתרמה", "התרומה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def context57bp8 : List String := ["אין", "בהן", "תשלומי", "כפל", "(וכו'):", "מנהני", "מילי", "דת\"ר", "(שמות", "כב,", "ח)", "על", "כל", "דבר", "פשע", "כלל", "על", "שור", "על", "חמור", "על", "שה", "על", "שלמה", "פרט", "על", "כל", "אבדה", "אשר", "יאמר", "חזר", "וכלל"]
def context58ap1 : List String := ["נשבעין", "לגזברין", "ואם", "לאו", "נשבעין", "לבני", "העיר", "ובני", "העיר", "שוקלין", "אחרים", "תחתיהן", "נמצאו", "או", "שהחזירום", "הגנבים", "אלו", "ואלו", "שקלים", "הם", "ואין", "עולין", "להם", "לשנה", "הבאה"]
inductive Item where
  | land | slave | deed | sacred | goods
  deriving DecidableEq
def included (i : Item) :=
  let movable := i != .land && i != .slave
  let intrinsic := i != .deed
  let peer := i != .sacred
  movable && intrinsic && peer
def party (withdrawn : Bool) := (withdrawn, !withdrawn)

theorem textualCase (i : Item) :
    ((words.drop 0).take 3 = ["כלל", "ופרט", "וכלל"] ∧
     (words.drop 22).take 2 = ["יצאו", "קרקעות"] ∧
     (words.drop 59).take 4 = ["ולא", "תשלומי", "שלשה", "וארבעה:"] ∧
     (words.drop 80).take 4 = ["כסף", "או", "כלים", "פרט"] ∧
     (words.drop 89).take 3 = ["כלל", "ופרט", "וכלל"] ∧
     (words.drop 111).take 2 = ["יצאו", "קרקעות"] ∧
     (words.drop 151).take 6 = ["חמור", "או", "שור", "או", "שה", "פרט"] ∧
     (words.drop 162).take 3 = ["כלל", "ופרט", "וכלל"] ∧
     (words.drop 184).take 2 = ["יצאו", "קרקעות"]) ∧
    (((context57bp8.drop 0).take 4 = ["אין", "בהן", "תשלומי", "כפל"]) ∧ (paragraph9 = paragraph13 ∧ paragraph13 = paragraph16 ∧ paragraph14 = paragraph17 ∧ (included i = true ↔ i = .goods) ∧ ((4-1, 5-1) : Nat × Nat) = (3,4))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (w : Bool) :
    ((words.drop 207).take 5 = ["שומר", "חנם", "אינו", "נשבע", "וכו':"] ∧
     (words.drop 212).take 9 = ["ורמינהו", "בני", "העיר", "ששלחו", "את", "שקליהן", "ונגנבו", "או", "שאבדו"] ∧
     (words.drop 221).take 3 = ["אם", "משנתרמה", "התרומה"]) ∧
    (((context58ap1.drop 0).take 12 = ["נשבעין", "לגזברין", "ואם", "לאו", "נשבעין", "לבני", "העיר", "ובני", "העיר", "שוקלין", "אחרים", "תחתיהן"]) ∧ ((party w).1 ≠ (party w).2 ∧ ((party w).2 = true ↔ w = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RepeatedExclusionsAndTheTownShekels
