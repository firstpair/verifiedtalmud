import VerifiedTalmud.Catalog
/-! 68a:5–6, 68a:7–8, 68a:9–11, 68a:15, 68a:16, 68a:17. Take the ruling Rav Yehuda reports in Rav’s name for a protruding limb. The rest can be permitted independently of return and without including that limb. Treat the boundary separately. Hold the example to the inherited priority discussed. Contrast a live head emerging at full term with a stillbirth. The inference compares these cases at term, leaving other categories fixed. The discussion offers one obstacle concerning the passage of birth and another about the significance of a face. Encode each as blocking its own direction. The subsequent comparison with the placenta is additional testimony and is independent of these two deductions. Use Rav Naḥman bar Yitzḥak’s distinction concerning the cut surface. Only the boundary changes status when the return is moved from before the decisive event to afterward. When separation preceded the maternal act, compare only the exterior and interior portions. The two have opposite statuses under either assignment of the independent surface flag. The sentence ends across the page. Condition on the maternal act preceding separation and compare Rabbi Meir’s classification with the Sages’ contact with a slaughtered tereifa. The flag records that specific dispute only. -/
namespace Talmud.TheReturnedLimbAndTheCutSurface
open Catalog

def paragraph5 : List String := ["תנן", "בהמה", "המקשה", "לילד", "והוציא", "העובר", "את", "ידו", "והחזירו", "מותר", "באכילה", "מאי", "לאו", "אאבר", "לא", "אעובר"]
def paragraph6 : List String := ["אי", "אעובר", "מאי", "איריא", "החזירו", "אפילו", "לא", "החזירו", "נמי", "הוא", "הדין", "אף", "על", "גב", "דלא", "החזירו", "ואיידי", "דקא", "בעי", "מיתנא", "סיפא", "הוציא", "את", "ראשו", "אף", "על", "פי", "שהחזירו", "הרי", "זה", "כילוד", "תנא", "נמי", "רישא", "החזירו"]
def paragraph7 : List String := ["וסיפא", "מאי", "קמשמע", "לן", "דכיון", "דיצא", "ראשו", "הויא", "לה", "לידה", "תנינא", "איזהו", "בכור", "לנחלה", "ואינו", "בכור", "לכהנים", "הבא", "אחר", "נפלים", "אף", "על", "פי", "שיצא", "ראשו", "חי", "או", "בן", "ט'", "שיצא", "ראשו", "מת"]
def paragraph8 : List String := ["טעמא", "דראשו", "מת", "הא", "ראשו", "חי", "הבא", "אחריו", "בכור", "לנחלה", "נמי", "לא", "הוי"]
def paragraph9 : List String := ["וכי", "תימא", "אשמעינן", "באדם", "וקא", "משמע", "לן", "בבהמה"]
def paragraph10 : List String := ["דאדם", "מבהמה", "לא", "יליף", "דאין", "פרוזדור", "לבהמה", "ובהמה", "מאדם", "לא", "ילפא", "דחשיב", "פרצוף", "פנים", "דידיה"]
def paragraph11 : List String := ["הא", "נמי", "תנינא", "שליא", "שיצתה", "מקצתה", "אסורה", "באכילה", "כסימן", "ולד", "באשה", "כך", "סימן", "ולד", "בבהמה"]
def paragraph15 : List String := ["ת\"ש", "בהמה", "המקשה", "לילד", "הוציא", "עובר", "את", "ידו", "והחזירה", "ואחר", "כך", "שחט", "את", "אמו", "מותר", "באכילה", "שחט", "את", "אמו", "ואחר", "כך", "החזירה", "אסור", "באכילה"]
def paragraph16 : List String := ["הוציא", "את", "ידו", "וחתכו", "ואח\"כ", "שחט", "את", "אמו", "שבחוץ", "טמא", "ואסור", "ושבפנים", "טהור", "ומותר"]
def paragraph17 : List String := ["שחט", "את", "אמו", "ואחר", "כך", "חתכו"]
def context68ap3 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "ואבר", "עצמו", "אסור"]
def context68ap14 : List String := ["לא", "לעולם", "אעובר", "וכדאמר", "רב", "נחמן", "בר", "יצחק", "לא", "נצרכה", "אלא", "למקום", "חתך", "הכא", "נמי", "לא", "נצרכה", "אלא", "למקום", "חתך"]
def context68bp1 : List String := ["הבשר", "מגע", "נבלה", "דברי", "רבי", "מאיר"]
def context68bp2 : List String := ["וחכמים", "אומרים", "מגע", "טרפה", "שחוטה"]
def context68bp5 : List String := ["כדאמר", "רב", "נחמן", "בר", "יצחק", "לא", "נצרכה", "אלא", "למקום", "חתך", "הכא", "נמי", "לא", "נצרכה", "אלא", "למקום", "חתך"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph15 ++ paragraph16 ++ paragraph17

inductive Part where
  | limb | surface | remainder
  deriving DecidableEq
def edible (p : Part) (back : Bool) := match p with
  | .limb => false
  | .surface => back
  | .remainder => true
def priorBirth (fullTerm liveHead : Bool) := fullTerm && liveHead
def analogies (outlet facialSign : Bool) := (!outlet, !facialSign)
def affected (beforeCut rabbiMeir : Bool) := beforeCut && rabbiMeir

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context68ap3.drop 4).take 2 = ["אמר", "רב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context68ap3.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context68ap14.drop 4).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-meir» then decide ((context68bp1.drop 4).take 2 = ["רבי", "מאיר"]) else
  false

theorem referent (back : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 5 = ["מאי", "לאו", "אאבר", "לא", "אעובר"] ∧
     (words.drop 27).take 5 = ["אף", "על", "גב", "דלא", "החזירו"]) ∧
    (edible .remainder back = true ∧ edible .limb back = false) := by
  refine ⟨by decide, ?_⟩
  cases back <;> decide

theorem priority (full live : Bool) :
    ((words.drop 77).take 6 = ["או", "בן", "ט'", "שיצא", "ראשו", "מת"] ∧
     (words.drop 86).take 10 = ["הא", "ראשו", "חי", "הבא", "אחריו", "בכור", "לנחלה", "נמי", "לא", "הוי"]) ∧
    ((priorBirth full true ≠ priorBirth full false ↔ full = true) ∧ priorBirth true live = live) := by
  refine ⟨by decide, ?_⟩
  cases full <;> cases live <;> decide

theorem twoDirections (a b : Bool) :
    ((words.drop 98).take 6 = ["אשמעינן", "באדם", "וקא", "משמע", "לן", "בבהמה"] ∧
     (words.drop 104).take 4 = ["דאדם", "מבהמה", "לא", "יליף"] ∧
     (words.drop 127).take 7 = ["כסימן", "ולד", "באשה", "כך", "סימן", "ולד", "בבהמה"]) ∧
    ((analogies a b = (false,false) ↔ a = true ∧ b = true) ∧ ((analogies a b).1 ≠ (analogies a b).2 ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem boundary (p : Part) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (context68bp5.drop 7).take 3 = ["אלא", "למקום", "חתך"] ∧
     (words.drop 142).take 8 = ["והחזירה", "ואחר", "כך", "שחט", "את", "אמו", "מותר", "באכילה"] ∧
     (words.drop 150).take 8 = ["שחט", "את", "אמו", "ואחר", "כך", "החזירה", "אסור", "באכילה"]) ∧
    (edible p true ≠ edible p false ↔ p = .surface) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem separated (b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 166).take 6 = ["שבחוץ", "טמא", "ואסור", "ושבפנים", "טהור", "ומותר"]) ∧
    (edible .limb b ≠ edible .remainder b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem contact (first : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context68bp2.drop 2).take 3 = ["מגע", "טרפה", "שחוטה"] ∧
     (words.drop 172).take 6 = ["שחט", "את", "אמו", "ואחר", "כך", "חתכו"]) ∧
    (affected first true ≠ affected first false ↔ first = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.TheReturnedLimbAndTheCutSurface
