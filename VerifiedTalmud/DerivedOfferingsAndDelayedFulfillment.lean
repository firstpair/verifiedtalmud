import VerifiedTalmud.Catalog
/-! 5b:1, 5b:10, 5b:15, 5b:16. Contrast retaining the original timing with treating the derived peace-offering according to its present class. Fix a peace-offering, not the original lamb. Rav Sheshet turns to a replacement after two festivals. In the earlier doubtful case neither bread choice would fit both thanksgiving and substitute, so no assured offering was available to delay. Compare the conjectured distinction based on whether the offering effects acceptance with the rule that delay by itself does not invalidate. Assume no independent defect. Distinguish delayed performance from an independent disqualifying cause. Ben Azzai excludes delay from the grounds for rejection. The question is why a second source for that conclusion is needed. -/
namespace Talmud.DerivedOfferingsAndDelayedFulfillment
open Catalog

def paragraph1 : List String := ["כפסח", "דמו", "קמ\"ל"]
def paragraph10 : List String := ["והא", "כיון", "דלאו", "בת", "הקרבה", "היא", "קרא", "למעוטי", "למה", "לי"]
def paragraph15 : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "הני", "מילי", "בכור", "דלאו", "בר", "הרצאה", "הוא", "אבל", "קדשים", "דבני", "הרצאה", "נינהו", "אימא", "לא", "לירצו", "קא", "משמע", "לן"]
def paragraph16 : List String := ["ואכתי"]
def context5ap9 : List String := ["אי", "הכי", "היינו", "שלמים", "תנא", "שלמים", "הבאין", "מחמת", "פסח", "ותנא", "שלמים", "הבאין", "מחמת", "עצמן", "סלקא", "דעתך", "אמינא", "הואיל", "ומחמת", "פסח", "קאתו"]
def context5bp9 : List String := ["היכי", "ליעביד", "ליקרבה", "וליקריב", "לחם", "בהדה", "דלמא", "תמורה", "היא", "ליקרבה", "בלא", "לחם", "דלמא", "תודה", "היא"]
def context5bp11 : List String := ["אמר", "רב", "ששת", "לעולם", "למעוטי", "חילופי", "עולה", "ושלמים", "והכא", "במאי", "עסקינן", "כגון", "שעברו", "עליו", "שני", "רגלים", "והומם", "וחיללו", "על", "אחר", "ועבר", "עליו", "רגל", "אחד", "סלקא", "דעתך", "אמינא", "הואיל", "ומכח", "קמא", "קאתי", "כמאן", "דעברו", "עליו", "ג'", "רגלים", "דמי", "קמ\"ל"]
def context5bp13 : List String := ["והיה", "בך", "חטא", "ולא", "בקרבנך", "חטא", "והא", "מהכא", "נפקא", "מדאחרים", "נפקא", "דתניא", "אחרים", "אומרים", "יכול", "יהא", "בכור", "שעברה", "שנתו", "כפסולי", "המוקדשין", "ויפסל"]
def context5bp14 : List String := ["תלמוד", "לומר", "(דברים", "יד,", "כג)", "ואכלת", "לפני", "ה'", "אלהיך", "מעשר", "דגנך", "תירושך", "ויצהרך", "ובכורות", "בקרך", "וצאנך", "מקיש", "בכור", "למעשר", "מה", "מעשר", "אינו", "נפסל", "משנה", "לחברתה", "אף", "בכור", "אינו", "נפסל", "משנה", "לחברתה"]
def context6ap1 : List String := ["מדבן", "עזאי", "נפקא", "דתניא", "בן", "עזאי", "אומר", "(ויקרא", "ז,", "ל)", "אותו"]
def context6ap2 : List String := ["מה", "ת\"ל", "לפי", "שנא'", "(דברים", "כג,", "כב)", "לא", "תאחר", "לשלמו", "שומע", "אני", "אף", "מאחר", "נדרו", "בבל", "ירצה", "ת\"ל", "אותו", "אותו", "בלא", "ירצה", "ואין", "מאחר", "נדרו", "בלא", "ירצה"]
def words : List String := paragraph1 ++ paragraph10 ++ paragraph15 ++ paragraph16

def oneDate (itself derived carry : Bool) := itself || (derived && carry)
def suitable (thanksgiving bread : Bool) := thanksgiving == bread
def rejected (late otherFault delayDisqualifies : Bool) :=
  otherFault || (late && delayDisqualifies)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context5bp11.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «shimon-b-azzai» then decide ((context6ap1.drop 4).take 2 = ["בן", "עזאי"]) else
  false

theorem origin (d : Bool) :
    ((context5ap9.drop 5).take 4 = ["שלמים", "הבאין", "מחמת", "פסח"] ∧
     (words.drop 0).take 3 = ["כפסח", "דמו", "קמ\"ל"]) ∧
    (oneDate false d true ≠ oneDate false d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem genuineOption (b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (context5bp9.drop 6).take 3 = ["דלמא", "תמורה", "היא"] ∧
     (context5bp9.drop 12).take 3 = ["דלמא", "תודה", "היא"] ∧
     (context5bp11.drop 20).take 4 = ["ועבר", "עליו", "רגל", "אחד"] ∧
     (words.drop 4).take 9 = ["כיון", "דלאו", "בת", "הקרבה", "היא", "קרא", "למעוטי", "למה", "לי"]) ∧
    (¬ (suitable true b = true ∧ suitable false b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem twoClasses (l effects : Bool) :
    ((context5bp13.drop 0).take 6 = ["והיה", "בך", "חטא", "ולא", "בקרבנך", "חטא"] ∧
     (context5bp14.drop 25).take 6 = ["אף", "בכור", "אינו", "נפסל", "משנה", "לחברתה"] ∧
     (words.drop 19).take 10 = ["בכור", "דלאו", "בר", "הרצאה", "הוא", "אבל", "קדשים", "דבני", "הרצאה", "נינהו"]) ∧
    (rejected l false effects ≠ rejected l false false ↔ l = true ∧ effects = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases effects <;> decide

theorem secondDerivation (d : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (context6ap2.drop 19).take 8 = ["אותו", "בלא", "ירצה", "ואין", "מאחר", "נדרו", "בלא", "ירצה"] ∧
     (words.drop 35).take 1 = ["ואכתי"]) ∧
    (rejected true d false = rejected false d false ∧ rejected true d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DerivedOfferingsAndDelayedFulfillment
