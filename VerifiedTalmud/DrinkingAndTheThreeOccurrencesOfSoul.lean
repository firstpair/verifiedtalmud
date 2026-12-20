import VerifiedTalmud.Catalog
/-! 120a:16–17, 120a:18–19, 120a:22, 120a:24–26, 120a:27–29, 120a:30–32, 120a:33–34. Use a narrow eating test as the initial reading. Deliberately solidified blood has been treated as food, while drinking melted fat requires a further inclusion to reach the stated liability. Apply the inclusion of drink taught by Reish Lakish to prohibited fat and leaven. Preserve the separate condition of bread for matza. The two tests diverge precisely for the edible liquid case in this model. For drinking, fix the inclusion and vary spoilage. The reply takes sunlight in this case to have spoiled the carcass, while the fire case remains edible. Record three possible distinctions in order, excision, no prior fitness, and no ordinary exception. These suffice to separate all six ordered pairs. The text also offers impurity when starting from the carcass. Test all choices of two sources and a target. The three stated distinctions supply a shared obstacle exactly when the target is absent from the pair. This proves independence under the specified objections. The final distinction requires an ordinary permission, as for fat of an undomesticated species. Neither an altar use nor the priestly allotment from that table can by itself supply it. Derivation alone carries the source minimum. On a common scale any positive smaller measure leaves a nonempty interval, witnessed at its lower endpoint. The next proposal reverses the direction of inference. -/
namespace Talmud.DrinkingAndTheThreeOccurrencesOfSoul
open Catalog

set_option maxRecDepth 4096

def paragraph16 : List String := ["תנן", "התם", "הקפה", "את", "הדם", "ואכלו", "או", "שהמחה", "את", "החלב", "וגמעו", "חייב"]
def paragraph17 : List String := ["בשלמא", "הקפה", "את", "הדם", "ואכלו", "כיון", "דאקפיה", "אחשובי", "אחשביה", "אלא", "המחה", "את", "החלב", "וגמעו", "אכילה", "כתיבא", "ביה", "והא", "לאו", "אכילה", "היא"]
def paragraph18 : List String := ["אמר", "ר\"ל", "אמר", "קרא", "(ויקרא", "ז,", "כ)", "נפש", "לרבות", "את", "השותה"]
def paragraph19 : List String := ["תניא", "נמי", "גבי", "חמץ", "כה\"ג", "המחהו", "וגמעו", "אם", "חמץ", "הוא", "ענוש", "כרת", "אם", "מצה", "היא", "אין", "אדם", "יוצא", "בה", "ידי", "חובתו", "בפסח"]
def paragraph22 : List String := ["ותניא", "נמי", "גבי", "נבלת", "עוף", "טהור", "כה\"ג", "המחהו", "באור", "טמא", "בחמה", "טהור", "והוינן", "בה", "אכילה", "כתיב", "ביה"]
def paragraph24 : List String := ["וצריכי", "דאי", "כתב", "רחמנא", "חלב", "חמץ", "לא", "אתי", "מיניה", "שכן", "לא", "היתה", "לו", "שעת", "הכושר", "נבלה", "לא", "אתי", "מיניה", "שכן", "ענוש", "כרת"]
def paragraph25 : List String := ["ואי", "כתב", "רחמנא", "חמץ", "חלב", "לא", "אתי", "מיניה", "שכן", "לא", "הותר", "מכללו", "ונבלה", "לא", "אתיא", "מיניה", "שכן", "ענוש", "כרת"]
def paragraph26 : List String := ["ואי", "כתב", "רחמנא", "בנבלה", "הנך", "לא", "אתיא", "מינה", "שכן", "מטמאה"]
def paragraph27 : List String := ["חדא", "מחדא", "לא", "אתיא", "תיתי", "חדא", "מתרתי", "הי", "תיתי", "לא", "לכתוב", "רחמנא", "בנבלה", "ותיתי", "מהנך", "מה", "להנך", "שכן", "ענוש", "כרת"]
def paragraph28 : List String := ["לא", "לכתוב", "רחמנא", "בחמץ", "ותיתי", "מהנך", "מה", "להנך", "שכן", "לא", "היתה", "להן", "שעת", "הכושר"]
def paragraph29 : List String := ["לא", "לכתוב", "רחמנא", "בחלב", "ותיתי", "מהנך", "מה", "להנך", "שכן", "לא", "הותר", "מכללן", "תאמר", "בחלב", "שהותר", "מכללו"]
def paragraph30 : List String := ["ומאי", "ניהו", "אילימא", "חלב", "בהמה", "לגבוה", "נבלה", "נמי", "אשתראי", "מליקת", "עוף", "לגבוה"]
def paragraph31 : List String := ["ואלא", "חלב", "חיה", "להדיוט", "נבלה", "נמי", "אשתראי", "מליקה", "דחטאת", "העוף", "לכהנים"]
def paragraph32 : List String := ["לעולם", "חלב", "חיה", "להדיוט", "ודקא", "קשיא", "לך", "כהנים", "כהנים", "משלחן", "גבוה", "קא", "זכו"]
def paragraph33 : List String := ["והא", "דתניא", "הטמאים", "לאסור", "צירן", "ורוטבן", "וקיפה", "שלהן", "למה", "לי", "ליגמר", "מהני"]
def paragraph34 : List String := ["צריכי", "דאי", "לא", "כתב", "רחמנא", "הוה", "אמינא", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון", "מה", "התם", "עד", "דאיכא", "כזית", "אף", "הכא", "נמי", "עד", "דאיכא", "כזית"]
def context120ap20 : List String := ["בשלמא", "אם", "מצה", "היא", "אין", "אדם", "יוצא", "בה", "ידי", "חובתו", "בפסח", "(דברים", "טז,", "ג)", "לחם", "עוני", "אמר", "רחמנא", "והאי", "לאו", "לחם", "עוני", "הוא", "אלא", "אם", "חמץ", "הוא", "ענוש", "כרת", "אכילה", "כתיבא", "ביה"]
def context120ap21 : List String := ["אמר", "ריש", "לקיש", "אמר", "קרא", "(שמות", "יב,", "טז)", "נפש", "לרבות", "את", "השותה"]
def context120ap23 : List String := ["אמר", "ריש", "לקיש", "אמר", "קרא", "(ויקרא", "ז,", "כה)", "נפש", "לרבות", "את", "השותה", "אי", "הכי", "בחמה", "נמי", "בחמה", "איסרוחי", "מסרח"]
def context120bp1 : List String := ["וליכתוב", "רחמנא", "בשרצים", "וליתו", "הנך", "וליגמרו", "מינייהו"]
def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph22 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27 ++ paragraph28 ++ paragraph29 ++ paragraph30 ++ paragraph31 ++ paragraph32 ++ paragraph33 ++ paragraph34

inductive CaseKind where
  | fat | leaven | bird
  deriving DecidableEq
open CaseKind
def covered (eating inclusion edible : Bool) := edible && (eating || inclusion)
def objection (s t u : CaseKind) :=
  (s != bird && t != bird && u == bird) ||
  (s != leaven && t != leaven && u == leaven) ||
  (s != fat && t != fat && u == fat)
def exceptionForAnyone (altarOnly priestly ordinary : Bool) :=
  (altarOnly || priestly || ordinary) && ordinary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 33).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem stateChange (i : Bool) :
    ((words.drop 2).take 10 = ["הקפה", "את", "הדם", "ואכלו", "או", "שהמחה", "את", "החלב", "וגמעו", "חייב"] ∧
     (words.drop 26).take 7 = ["אכילה", "כתיבא", "ביה", "והא", "לאו", "אכילה", "היא"]) ∧
    (covered true i true = true ∧ (covered false i true = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem bread (e ok : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context120ap20.drop 14).take 4 = ["לחם", "עוני", "אמר", "רחמנא"] ∧
     (context120ap21.drop 8).take 4 = ["נפש", "לרבות", "את", "השותה"] ∧
     (words.drop 40).take 4 = ["נפש", "לרבות", "את", "השותה"] ∧
     (words.drop 51).take 14 = ["אם", "חמץ", "הוא", "ענוש", "כרת", "אם", "מצה", "היא", "אין", "אדם", "יוצא", "בה", "ידי", "חובתו"]) ∧
    (covered e true ok ≠ covered e false ok ↔ ok = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases ok <;> decide

theorem heat (spoiled : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context120ap23.drop 16).take 3 = ["בחמה", "איסרוחי", "מסרח"] ∧
     (words.drop 69).take 9 = ["נבלת", "עוף", "טהור", "כה\"ג", "המחהו", "באור", "טמא", "בחמה", "טהור"]) ∧
    ((covered false true (!spoiled) = true ↔ spoiled = false) ∧ covered false false (!spoiled) = false) := by
  refine ⟨by decide, ?_⟩
  cases spoiled <;> decide

theorem oneText (x y : CaseKind) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 88).take 10 = ["חמץ", "לא", "אתי", "מיניה", "שכן", "לא", "היתה", "לו", "שעת", "הכושר"] ∧
     (words.drop 109).take 8 = ["חלב", "לא", "אתי", "מיניה", "שכן", "לא", "הותר", "מכללו"] ∧
     (words.drop 128).take 6 = ["הנך", "לא", "אתיא", "מינה", "שכן", "מטמאה"]) ∧
    (objection x x y = true ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem twoTexts (x y z : CaseKind) :
    ((words.drop 149).take 5 = ["מה", "להנך", "שכן", "ענוש", "כרת"] ∧
     (words.drop 160).take 8 = ["מה", "להנך", "שכן", "לא", "היתה", "להן", "שעת", "הכושר"] ∧
     (words.drop 176).take 8 = ["שכן", "לא", "הותר", "מכללן", "תאמר", "בחלב", "שהותר", "מכללו"]) ∧
    (objection x y z = true ↔ z ≠ x ∧ z ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> cases z <;> decide

theorem exceptionScope (a p o : Bool) :
    ((words.drop 190).take 6 = ["נבלה", "נמי", "אשתראי", "מליקת", "עוף", "לגבוה"] ∧
     (words.drop 203).take 4 = ["מליקה", "דחטאת", "העוף", "לכהנים"] ∧
     (words.drop 215).take 5 = ["כהנים", "משלחן", "גבוה", "קא", "זכו"]) ∧
    (exceptionForAnyone a p o = o ∧ exceptionForAnyone a true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> cases o <;> decide

theorem inheritedMinimum (smaller olive : Nat) :
    ((context120bp1.drop 0).take 3 = ["וליכתוב", "רחמנא", "בשרצים"] ∧
     (words.drop 222).take 8 = ["הטמאים", "לאסור", "צירן", "ורוטבן", "וקיפה", "שלהן", "למה", "לי"] ∧
     (words.drop 239).take 11 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון", "מה", "התם", "עד", "דאיכא", "כזית"]) ∧
    ((∃ amount : Nat, smaller ≤ amount ∧ amount < olive) ↔ smaller < olive) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨n, h, k⟩
    omega
  · intro h
    exact ⟨smaller, Nat.le_refl _, h⟩

end Talmud.DrinkingAndTheThreeOccurrencesOfSoul
