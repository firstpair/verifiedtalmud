import VerifiedTalmud.Catalog
/-! 33a:1, 33a:3–4, 33a:5–6, 33a:8, 33a:10–11, 33a:12–13. Distinguish the covered inner bowl from its carrier. Take the heap as a positive excess above a level fill, with no numerical estimate of the incense volume. Distinguish covering spilled coals or a creeping thing on Shabbat from lowering ash. For descent assume both a pulling and a restraining grip. Compare the summons to prostrate oneself, the summons to sing and the duty of stationing those who are impure at the eastern gate. Model the two ash removers as preceding the incense party. Only the later of their times matters for checking both precedences. Count only incense displaced into the carrier. If the assistant returns it all, that spill leaves the amount available for spreading unchanged. Treat the special address to the High Priest as a form of the same order. For both, require withdrawal of the people before burning. -/
namespace Talmud.IncenseVesselsAndSignals
open Catalog

def paragraph1 : List String := ["מלא", "וגדוש", "קטרת", "וכסוי", "היה", "לו", "וכמין", "מטוטלת", "היה", "עליו", "מלמעלן:"]
def paragraph3 : List String := ["ובשבת", "כופין", "עליהם", "פסכתר", "ופסכתר", "הייתה", "כלי", "גדול", "מחזקת", "לתך", "ושתי", "שרשרות", "היו", "בה", "אחת", "שהוא", "מושך", "בה", "ויורד", "ואחת", "שהוא", "אוחז", "בה", "מלמעלן", "בשביל", "שלא", "תתגלגל"]
def paragraph4 : List String := ["ושלושה", "דברים", "הייתה", "משמשת", "כופין", "אותה", "על", "גבי", "גחלים", "ועל", "השרץ", "בשבת", "ומורידין", "בה", "את", "הדשן", "מעל", "גבי", "המזבח:"]
def paragraph5 : List String := ["ו", "הגיעו", "בין", "האולם", "ולמזבח", "נטל", "אחד", "את", "המגרפה", "וזרקה", "בין", "האולם", "ולמזבח", "אין", "אדם", "שומע", "קול", "חברו", "בירושלים", "מקול", "המגרפה"]
def paragraph6 : List String := ["ושלושה", "דברים", "הייתה", "משמשת", "כהן", "שהוא", "שומע", "את", "קולה", "יודע", "שאחיו", "הכוהנים", "נכנסים", "להשתחוות", "והוא", "רץ", "ובא", "ובן", "לוי", "שהוא", "שומע", "את", "קולה", "יודע", "שאחיו", "הלויים", "נכנסין", "לדבר", "בשיר", "והוא", "רץ", "ובא", "וראש", "המעמד", "היה", "מעמיד", "את", "הטמאים", "בשערי", "המזרח:"]
def paragraph8 : List String := ["א", "החלו", "עולים", "במעלות", "האולם", "מי", "שזכו", "בדישון", "מזבח", "הפנימי", "והמנורה", "היו", "מקדימים", "לפניהם", "מי", "שזכה", "בדישון", "מזבח", "הפנימי", "נכנס", "ונטל", "את", "הטני", "והשתחוה", "ויצא"]
def paragraph10 : List String := ["ב", "מי", "שזכה", "במחתה", "צבר", "את", "הגחלים", "על", "גבי", "המזבח", "ורדדן", "בשולי", "המחתה", "והשתחוה", "ויצא:"]
def paragraph11 : List String := ["ג", "מי", "שזכה", "בקטרת", "היה", "נוטל", "את", "הבזך", "מתוך", "הכף", "ונותנו", "לאוהבו", "או", "לקרובו", "נתפזר", "ממנו", "לתוכו", "נותנו", "לו", "בחפניו", "ומלמדים", "אותו", "הוי", "זהיר", "שמא", "תתחיל", "מפניך", "שלא", "תכוה"]
def paragraph12 : List String := ["התחיל", "מרדדן", "ויוצא", "לא", "היה", "המקטיר", "מקטיר", "עד", "שהממונה", "אומר", "לו", "הקטר", "ואם", "היה", "כ\"ג", "הממונה", "אומר", "לו", "אישי", "כהן", "גדול", "הקטר"]
def paragraph13 : List String := ["פרשו", "העם", "והקטיר", "והשתחוה", "ויצא:"]
def context32bp12 : List String := ["ד", "מי", "שזכה", "בקטרת", "הי'", "נוטל", "את", "הכף", "והכף", "דומה", "לתרקב", "גדול", "של", "זהב", "מחזקת", "שלשה", "קבין", "והבזך", "היה", "בתוכו"]
def context33ap2 : List String := ["ה", "מי", "שזכה", "במחתה", "נטל", "מחתת", "הכסף", "ועלה", "לראש", "המזבח", "ופנה", "את", "הגחלים", "הילך", "וחתה", "מן", "המאוכלות", "הפנימיות", "ירד", "ועירן", "לתוך", "של", "זהב", "נתפזר", "ממנה", "כקב", "גחלים", "והיה", "מכבדן", "לאמה"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph8 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

inductive Listener where
  | priest | levite | head
  deriving DecidableEq
inductive Action where
  | bow | sing | station
  deriving DecidableEq
def response : Listener → Action
  | .priest => .bow
  | .levite => .sing
  | .head => .station
def beginIncense (ordered clearRoom : Bool) := ordered && clearRoom

theorem coveredBowl (base fill heap : Nat) :
    ((context32bp12.drop 17).take 3 = ["והבזך", "היה", "בתוכו"] ∧
     (words.drop 0).take 6 = ["מלא", "וגדוש", "קטרת", "וכסוי", "היה", "לו"]) ∧
    (heap > 0 → base + fill < base + (fill + heap)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem twoChains (lower pull hold : Bool) :
    ((context33ap2.drop 23).take 4 = ["נתפזר", "ממנה", "כקב", "גחלים"] ∧
     (words.drop 21).take 4 = ["ושתי", "שרשרות", "היו", "בה"] ∧
     (words.drop 50).take 7 = ["ומורידין", "בה", "את", "הדשן", "מעל", "גבי", "המזבח:"]) ∧
    ((lower && !(pull && hold)) = true ↔ lower = true ∧ (pull = false ∨ hold = false)) := by
  refine ⟨by decide, ?_⟩
  cases lower <;> cases pull <;> cases hold <;> decide

theorem oneSignal (a b : Listener) :
    ((words.drop 76).take 2 = ["מקול", "המגרפה"] ∧
     (words.drop 78).take 4 = ["ושלושה", "דברים", "הייתה", "משמשת"]) ∧
    (response a = response b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem advanceParty (altar lamps party : Nat) :
    ((words.drop 123).take 9 = ["מי", "שזכו", "בדישון", "מזבח", "הפנימי", "והמנורה", "היו", "מקדימים", "לפניהם"]) ∧
    (max altar lamps < party ↔ altar < party ∧ lamps < party) := by
  refine ⟨by decide, ?_⟩
  omega

theorem spillage (spill bowl : Nat) :
    ((words.drop 147).take 7 = ["צבר", "את", "הגחלים", "על", "גבי", "המזבח", "ורדדן"] ∧
     (words.drop 172).take 6 = ["נתפזר", "ממנו", "לתוכו", "נותנו", "לו", "בחפניו"]) ∧
    (spill ≤ bowl → bowl - spill + spill = bowl) := by
  refine ⟨by decide, ?_⟩
  omega

theorem leaveTheRoom (ordered clearRoom : Bool) :
    ((words.drop 194).take 5 = ["עד", "שהממונה", "אומר", "לו", "הקטר"] ∧
     (words.drop 209).take 3 = ["פרשו", "העם", "והקטיר"]) ∧
    (beginIncense ordered clearRoom ≠ ordered ↔ ordered = true ∧ clearRoom = false) := by
  refine ⟨by decide, ?_⟩
  cases ordered <;> cases clearRoom <;> decide

end Talmud.IncenseVesselsAndSignals
