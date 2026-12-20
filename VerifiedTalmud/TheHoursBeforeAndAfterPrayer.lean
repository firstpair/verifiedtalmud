import VerifiedTalmud.Catalog
/-! 32b:17, 32b:20, 32b:25, 32b:30–31. Represent the favorable events of the offerings and Sinai together and the calf separately. Rabbi Elazar’s report from Rabbi Oshaya places the latter alone under the clause about forgetting. In this two-way classification the outcomes differ. Use the practice under discussion with one hour before, one for prayer, and one afterward. The verse cited by Rabbi Yehoshua ben Levi introduces waiting. A count of the prayer hours alone omits twice that count. The answer speaks of preservation and blessing. For three cycles in a 24-hour day, even before other uses the two activities must share at most fifteen separate hours. The model places no numerical value on either blessing. Use the officer’s concession on the next page and the comparison of sovereigns. Let each flag mean that the corresponding audience precludes a greeting. If the lesser suffices, adding the greater cannot reverse restraint. This models his argument alone, leaving Rav Yosef’s distinction and the danger cases separate. -/
namespace Talmud.TheHoursBeforeAndAfterPrayer
open Catalog

def paragraph17 : List String := ["(ישעיהו", "מט,", "טו)", "התשכח", "אשה", "עולה", "אמר", "הקב\"ה", "כלום", "אשכח", "עולות", "אילים", "ופטרי", "רחמים", "שהקרבת", "לפני", "במדבר", "אמרה", "לפניו", "רבש\"ע", "הואיל", "ואין", "שכחה", "לפני", "כסא", "כבודך", "שמא", "לא", "תשכח", "לי", "מעשה", "העגל", "אמר", "לה", "(ישעיהו", "מט,", "טו)", "גם", "אלה", "תשכחנה"]
def paragraph20 : List String := ["חסידים", "הראשונים", "היו", "שוהין", "שעה", "אחת:"]
def paragraph25 : List String := ["אלא", "מתוך", "שחסידים", "הם", "תורתם", "משתמרת", "ומלאכתן", "מתברכת:"]
def paragraph30 : List String := ["ת\"ר", "מעשה", "בחסיד", "אחד", "שהיה", "מתפלל", "בדרך", "בא", "שר", "אחד", "ונתן", "לו", "שלום", "ולא", "החזיר", "לו", "שלום", "המתין", "לו", "עד", "שסיים", "תפלתו", "לאחר", "שסיים", "תפלתו", "א\"ל", "ריקא", "והלא", "כתוב", "בתורתכם", "(דברים", "ד,", "ט)", "רק", "השמר", "לך", "ושמור", "נפשך", "וכתיב", "(דברים", "ד,", "טו)", "ונשמרתם", "מאד", "לנפשותיכם", "כשנתתי", "לך", "שלום", "למה", "לא", "החזרת", "לי", "שלום", "אם", "הייתי", "חותך", "ראשך", "בסייף", "מי", "היה", "תובע", "את", "דמך", "מידי"]
def paragraph31 : List String := ["א\"ל", "המתן", "לי", "עד", "שאפייסך", "בדברים", "א\"ל", "אילו", "היית", "עומד", "לפני", "מלך", "בשר", "ודם", "ובא", "חברך", "ונתן", "לך", "שלום", "היית"]
def context32bp19 : List String := ["והיינו", "דא\"ר", "אלעזר", "א\"ר", "אושעיא", "מאי", "דכתיב", "גם", "אלה", "תשכחנה", "זה", "מעשה", "העגל", "ואנכי", "לא", "אשכחך", "זה", "מעשה", "סיני:"]
def context32bp21 : List String := ["מנא", "הני", "מילי", "א\"ר", "יהושע", "ב\"ל", "אמר", "קרא", "(תהלים", "פד,", "ה)", "אשרי", "יושבי", "ביתך"]
def context32bp27 : List String := ["אמר", "רב", "יוסף", "לא", "שנו", "אלא", "למלכי", "ישראל", "אבל", "למלכי", "עכו\"ם", "פוסק"]
def context32bp18 : List String := ["אמרה", "לפניו", "רבש\"ע", "הואיל", "ויש", "שכחה", "לפני", "כסא", "כבודך", "שמא", "תשכח", "לי", "מעשה", "סיני", "אמר", "לה", "(ישעיהו", "מט,", "טו)", "ואנכי", "לא", "אשכחך"]
def context32bp23 : List String := ["תניא", "נמי", "הכי", "המתפלל", "צריך", "שישהא", "שעה", "אחת", "קודם", "תפלתו", "ושעה", "אחת", "אחר", "תפלתו", "קודם", "תפלתו", "מנין", "שנא'", "אשרי", "יושבי", "ביתך", "לאחר", "תפלתו", "מנין", "דכתיב", "אך", "צדיקים", "יודו", "לשמך", "ישבו", "ישרים", "את", "פניך"]
def context32bp24 : List String := ["תנו", "רבנן", "חסידים", "הראשונים", "היו", "שוהין", "שעה", "אחת", "ומתפללין", "שעה", "אחת", "וחוזרין", "ושוהין", "שעה", "אחת", "וכי", "מאחר", "ששוהין", "תשע", "שעות", "ביום", "בתפלה", "תורתן", "היאך", "משתמרת", "ומלאכתן", "היאך", "נעשית"]
def context33ap1 : List String := ["מחזיר", "לו", "א\"ל", "לאו", "ואם", "היית", "מחזיר", "לו", "מה", "היו", "עושים", "לך", "א\"ל", "היו", "חותכים", "את", "ראשי", "בסייף", "א\"ל", "והלא", "דברים", "ק\"ו", "ומה", "אתה", "שהיית", "עומד", "לפני", "מלך", "בשר", "ודם", "שהיום", "כאן", "ומחר", "בקבר", "כך", "אני", "שהייתי", "עומד", "לפני", "מלך", "מלכי", "המלכים", "הקב\"ה", "שהוא", "חי", "וקיים", "לעד", "ולעולמי", "עולמים", "על", "אחת", "כמה", "וכמה"]
def context32bp29 : List String := ["לא", "קשיא", "הא", "דאפשר", "לקצר", "(יקצר", "ואם", "לאו", "פוסק)"]
def words : List String := paragraph17 ++ paragraph20 ++ paragraph25 ++ paragraph30 ++ paragraph31

def keep (merit calf : Bool) := merit && !calf
def hours (n : Nat) := n + n + n
def salute (lesser greater : Bool) := !lesser && !greater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context32bp19.drop 2).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((context32bp19.drop 4).take 1 = ["אושעיא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((context32bp21.drop 4).take 2 = ["יהושע", "ב\"ל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context32bp27.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem twoMemories (merit : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (context32bp18.drop 9).take 5 = ["שמא", "תשכח", "לי", "מעשה", "סיני"] ∧
     (words.drop 37).take 3 = ["גם", "אלה", "תשכחנה"]) ∧
    (keep true false ≠ keep false true ∧ (keep merit false = keep false true ↔ merit = false)) := by
  refine ⟨by decide, ?_⟩
  cases merit <;> decide

theorem duration (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (context32bp23.drop 6).take 8 = ["שעה", "אחת", "קודם", "תפלתו", "ושעה", "אחת", "אחר", "תפלתו"] ∧
     (words.drop 40).take 6 = ["חסידים", "הראשונים", "היו", "שוהין", "שעה", "אחת:"]) ∧
    (hours n - n = 2*n ∧ (hours n = 9 ↔ n = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold hours
  omega

theorem timeBudget (study work : Nat) :
    ((context32bp24.drop 18).take 4 = ["תשע", "שעות", "ביום", "בתפלה"] ∧
     (words.drop 50).take 4 = ["תורתם", "משתמרת", "ומלאכתן", "מתברכת:"]) ∧
    (hours 3 + study + work ≤ 24 ↔ study + work ≤ 15) := by
  refine ⟨by decide, ?_⟩
  unfold hours
  omega

theorem analogy (higher lower : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (context33ap1.drop 0).take 4 = ["מחזיר", "לו", "א\"ל", "לאו"] ∧
     (context32bp29.drop 2).take 3 = ["הא", "דאפשר", "לקצר"] ∧
     (words.drop 67).take 4 = ["ולא", "החזיר", "לו", "שלום"] ∧
     (words.drop 125).take 7 = ["אילו", "היית", "עומד", "לפני", "מלך", "בשר", "ודם"]) ∧
    (salute true higher = false ∧ (salute lower true = salute lower false ↔ lower = true)) := by
  refine ⟨by decide, ?_⟩
  cases higher <;> cases lower <;> decide

end Talmud.TheHoursBeforeAndAfterPrayer
