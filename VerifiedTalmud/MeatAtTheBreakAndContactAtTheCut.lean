import VerifiedTalmud.Catalog
/-! 85a:1, 85a:2–4, 85a:5–6, 85a:11–13, 85a:14, 85a:19. Each flag means an olive bulk at the very break. Allowing the quantity to be inside the bone changes an outside-only test even when meat elsewhere is ignored. Restrict to bones otherwise covered by the ban. Its repetition for the second Passover rules out the suggested exception to reach marrow. Assume the outer meat is removed at the proposed break. Combine the two independently sufficient obstacles in the replies, cracking into a covered part or marrow in the thighbone. Under the concealed-contact answer even a sufficient amount cannot transmit through this interface. Compare presence and absence of the proposed decree. Set contact and the putative decree to true. Assume an egg bulk entails an olive bulk. Compare the two threshold traditions and locate the only disagreement. The continuation interprets outside as beyond the assigned eating group. Compare an inter-house transfer with a change of company in the same building, leaving the completion of carrying aside. -/
namespace Talmud.MeatAtTheBreakAndContactAtTheCut
open Catalog

set_option maxRecDepth 4096

def paragraph1 : List String := ["לא", "הכי", "קאמר", "אחד", "עצם", "שיש", "עליו", "כזית", "בשר", "מבחוץ", "ואחד", "עצם", "שאין", "עליו", "כזית", "בשר", "מבחוץ", "ויש", "עליו", "כזית", "בשר", "מבפנים", "במקום", "שבירה"]
def paragraph2 : List String := ["והתניא", "(שמות", "יב,", "מו)", "ועצם", "לא", "תשברו", "בו", "אחד", "עצם", "שיש", "בו", "מוח", "ואחד", "עצם", "שאין", "בו", "מוח", "ומה", "אני", "מקיים", "(שמות", "יב,", "ח)", "ואכלו", "את", "הבשר", "בלילה", "הזה", "בבשר", "שעל", "גבי", "העצם"]
def paragraph3 : List String := ["או", "אינו", "אלא", "בבשר", "שבתוך", "העצם", "ומה", "אני", "מקיים", "ועצם", "לא", "תשברו", "בו", "בעצם", "שאין", "בו", "מוח", "אבל", "בעצם", "שיש", "בו", "מוח", "שובר", "ואוכל", "ואל", "תתמה", "שהרי", "יבא", "עשה", "וידחה", "ל\"ת"]
def paragraph4 : List String := ["כשהוא", "אומר", "(במדבר", "ט,", "יב)", "ועצם", "לא", "ישברו", "בו", "בפסח", "שני", "שאין", "ת\"ל", "שהרי", "כבר", "נאמר", "(במדבר", "ט,", "יב)", "ככל", "חקת", "הפסח", "יעשו", "אותו", "הוי", "אומר", "אחד", "עצם", "שיש", "בו", "מוח", "ואחד", "עצם", "שאין", "בו", "מוח"]
def paragraph5 : List String := ["מיתיבי", "אבר", "שיצא", "מקצתו", "חותך", "עד", "מקום", "שמגיע", "לעצם", "וקולף", "עד", "שמגיע", "לפרק", "וחותך"]
def paragraph6 : List String := ["ואי", "אמרת", "אבר", "שאין", "עליו", "כזית", "בשר", "במקום", "זה", "ויש", "במקום", "אחר", "אין", "בו", "משום", "שבירת", "העצם", "למה", "לי", "דקולף", "עד", "שמגיע", "לפרק", "וחותך", "נקלוף", "ביה", "פורתא", "ונתבריה"]
def paragraph11 : List String := ["איבעיא", "להו", "יוצא", "גזרו", "רבנן", "טומאה", "או", "לא", "מי", "אמרינן", "נותר", "דגזרו", "טומאה", "דאתי", "לאיעצולי", "ביה", "אבל", "יוצא", "אפוקי", "בידים", "לא", "מפקי", "ליה", "בידים", "לא", "גזרו", "ביה", "רבנן", "טומאה", "או", "דילמא", "לא", "שנא"]
def paragraph12 : List String := ["ת\"ש", "אבר", "שיצא", "מקצתו", "חותך", "עד", "שמגיע", "לעצם", "וקולף", "עד", "שמגיע", "לפרק", "וחותך", "וא\"א", "גזרו", "ביה", "רבנן", "טומאה", "כי", "חתיך", "ליה", "מאי", "הוי", "הא", "קמטמא", "ליה"]
def paragraph13 : List String := ["טומאת", "סתרים", "היא", "וטומאת", "סתרים", "לא", "מטמיא"]
def paragraph14 : List String := ["ולרבינא", "דאמר", "חיבורי", "אוכלין", "לאו", "חיבור", "הוא", "וכמאן", "דמפרתי", "דמי", "מאי", "איכא", "למימר", "הא", "קנגע", "בהדדי", "וקא", "מטמא", "אלא", "למאן", "דמתני", "כזית", "דלית", "ביה", "כזית", "ומאן", "דמתני", "כביצה", "דלית", "ביה", "כביצה"]
def paragraph19 : List String := ["ומוציא", "בשר", "פסח"]
def context84bp20 : List String := ["איתיביה", "רבי", "יוחנן", "לרבי", "שמעון", "בן", "לקיש", "ועצם", "לא", "תשברו", "בו", "אחד", "עצם", "שיש", "עליו", "כזית", "בשר", "ואחד", "עצם", "שאין", "עליו", "כזית", "בשר", "מאי", "אין", "עליו", "כזית", "בשר", "אילימא", "דאין", "עליו", "כזית", "בשר", "כלל", "אמאי", "יש", "בו", "משום", "שבירת", "העצם", "אלא", "לאו", "הכי", "קאמר", "אחד", "עצם", "שיש", "עליו", "כזית", "בשר", "במקום", "זה", "ואחד", "שאין", "עליו", "כזית", "בשר", "במקום", "זה", "ויש", "עליו", "כזית", "בשר", "במקום", "אחר", "(קשיא", "לרבי", "שמעון", "בן", "לקיש)"]
def context84bp21 : List String := ["א\"ל"]
def context85ap7 : List String := ["אביי", "אמר", "משום", "פקע", "רבינא", "אמר", "בקולית"]
def context85bp1 : List String := ["מחבורה", "לחבורה", "מנין", "דתניא", "(שמות", "יב,", "מו)", "לא", "תוציא", "מן", "הבית", "מן", "הבשר", "חוצה", "אין", "לי", "אלא", "מבית", "לבית", "מחבורה", "לחבורה", "מנין", "ת\"ל", "חוצה", "חוץ", "לאכילתו"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph19

def atBreak (outer marrow : Bool) := outer || marrow
def noBreak (override marrow : Bool) := !(override && marrow)
def safeCut (outer marrow crack : Bool) := !(atBreak outer marrow || crack)
def impurity (decree exposed enough : Bool) := decree && exposed && enough
def beyond (house company : Bool) := house || company

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context84bp20.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context84bp20.drop 3).take 4 = ["לרבי", "שמעון", "בן", "לקיש"]) else
  if p = «abaye» then decide ((context85ap7.drop 0).take 4 = ["אביי", "אמר", "משום", "פקע"]) else
  if p = «ravina-(i)» then decide ((words.drop 232).take 1 = ["ולרבינא"]) else
  false

theorem innerMeat (o m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context84bp21.drop 0).take 1 = ["א\"ל"] ∧
     (words.drop 17).take 7 = ["ויש", "עליו", "כזית", "בשר", "מבפנים", "במקום", "שבירה"]) ∧
    (atBreak o m ≠ o ↔ o = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

theorem marrow (m : Bool) :
    ((words.drop 32).take 10 = ["אחד", "עצם", "שיש", "בו", "מוח", "ואחד", "עצם", "שאין", "בו", "מוח"] ∧
     (words.drop 83).take 5 = ["שהרי", "יבא", "עשה", "וידחה", "ל\"ת"] ∧
     (words.drop 93).take 6 = ["ועצם", "לא", "ישברו", "בו", "בפסח", "שני"]) ∧
    (noBreak true m ≠ noBreak false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem peeling (m c : Bool) :
    (inPassage «abaye» = true ∧
     (context85ap7.drop 4).take 3 = ["רבינא", "אמר", "בקולית"] ∧
     (words.drop 133).take 5 = ["וקולף", "עד", "שמגיע", "לפרק", "וחותך"] ∧
     (words.drop 162).take 4 = ["נקלוף", "ביה", "פורתא", "ונתבריה"]) ∧
    (safeCut false m c = false ↔ m = true ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem concealed (q : Bool) :
    ((words.drop 168).take 6 = ["יוצא", "גזרו", "רבנן", "טומאה", "או", "לא"] ∧
     (words.drop 222).take 3 = ["הא", "קמטמא", "ליה"] ∧
     (words.drop 228).take 4 = ["וטומאת", "סתרים", "לא", "מטמיא"]) ∧
    (impurity true false q = impurity false false q ∧ impurity true false q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem threshold (egg olive : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 234).take 5 = ["חיבורי", "אוכלין", "לאו", "חיבור", "הוא"] ∧
     (words.drop 254).take 3 = ["דלית", "ביה", "כזית"] ∧
     (words.drop 260).take 3 = ["דלית", "ביה", "כביצה"]) ∧
    ((egg = true → olive = true) → (impurity true true egg ≠ impurity true true olive ↔ egg = false ∧ olive = true)) := by
  refine ⟨by decide, ?_⟩
  cases egg <;> cases olive <;> decide

theorem otherCompany (h c : Bool) :
    ((context85bp1.drop 22).take 4 = ["ת\"ל", "חוצה", "חוץ", "לאכילתו"] ∧
     (words.drop 263).take 3 = ["ומוציא", "בשר", "פסח"]) ∧
    (beyond h c ≠ h ↔ h = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.MeatAtTheBreakAndContactAtTheCut
