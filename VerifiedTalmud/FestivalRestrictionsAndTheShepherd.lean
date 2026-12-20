import VerifiedTalmud.Catalog
/-! 37a:3–4, 37a:7–8, 37a:9, 37a:17, 37a:18, 37a:21. The fear of recording transactions and the likeness to commerce are given for different groups of acts. Each suffices in the respective examples without requiring the other. Rabbi Yitzḥak reads the list as extending a safeguard to the discretionary and then the obligatory cases. Its application across the listed classes includes a mitzva even if neither earlier label is selected. The roof opening supplies a Festival permission without a Shabbat permission. Rav Yosef compares an animal rescue including Rabbi Yehoshua’s device, and Abaye challenges the analogy. A single exception leaves the common list intact if confined to listed cases. Rav Pappa’s explanation by the schools needs a link from carrying to handling. The response treats handling as preparatory to carrying, a premise without which the inference fails. In the mishna’s default case the owner’s limit continues. Delivery without a fixed choice of keeper when the day began cannot by itself establish a new limit in the proposed reconciliation. The next side names Rabbi Dosa or, alternatively, Abba Shaul. With one expected shepherd the destination is fixed in advance. Two possible shepherds leave it open, allowing the mishna’s rule even after delivery. -/
namespace Talmud.FestivalRestrictionsAndTheShepherd
open Catalog

def paragraph3 : List String := ["וכלהו", "טעמא", "מאיגזרה", "שמא", "יכתוב:"]
def paragraph4 : List String := ["ואלו", "הן", "משום", "מצוה", "לא", "מקדישין", "ולא", "מעריכין", "ולא", "מחרימין:", "גזרה", "משום", "מקח", "וממכר:"]
def paragraph7 : List String := ["והני", "משום", "רשות", "איכא", "משום", "שבות", "ליכא", "והני", "משום", "מצוה", "איכא", "משום", "שבות", "ליכא"]
def paragraph8 : List String := ["א\"ר", "יצחק", "לא", "מבעיא", "קאמר", "לא", "מבעיא", "שבות", "גרידתא", "דאסור", "אלא", "אפי'", "שבות", "דרשות", "נמי", "אסור", "ולא", "מבעיא", "שבות", "דרשות", "דאסור", "אלא", "אפי'", "שבות", "דמצוה", "נמי", "אסור:"]
def paragraph9 : List String := ["כל", "אלו", "ביו\"ט", "אמרו:", "ורמינהו", "משילין", "דרך", "ארובה", "ביו\"ט", "אבל", "לא", "בשבת"]
def paragraph17 : List String := ["דלמא", "לא", "היא", "עד", "כאן", "לא", "קא", "אמרי", "בית", "שמאי", "התם", "אלא", "אהוצאה", "אבל", "אטלטול", "לא", "אטו", "טלטול", "לאו", "צורך", "הוצאה", "הוא:"]
def paragraph18 : List String := ["מתני׳", "הבהמה", "והכלים", "כרגלי", "הבעלים", "המוסר", "בהמתו", "לבנו", "או", "לרועה", "הרי", "אלו", "כרגלי", "הבעלים"]
def paragraph21 : List String := ["גמ׳", "מתניתין"]
def context37ap10 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "הא", "ר\"א", "הא", "ר'", "יהושע"]
def context37ap12 : List String := ["ר'", "יהושע", "אומר", "מעלה", "את", "הראשון", "ע\"מ", "לשוחטו", "ואינו", "שוחטו", "וחוזר", "ומערים", "ומעלה", "השני", "רצה", "זה", "שוחט", "רצה", "זה", "שוחט"]
def context37ap13 : List String := ["א\"ל", "אביי", "ממאי", "דילמא", "עד", "כאן", "לא", "קאמר", "ר\"א", "התם", "אלא", "דאפשר", "בפרנסה", "אבל", "הכא", "דלא", "אפשר", "בפרנסה", "לא"]
def context37ap15 : List String := ["אלא", "אמר", "רב", "פפא", "לא", "קשיא", "הא", "בית", "שמאי", "הא", "בית", "הלל"]
def context37bp1 : List String := ["דלא", "כר'", "דוסא", "דתניא", "ר'", "דוסא", "אומר", "ואמרי", "לה", "אבא", "שאול", "אומר", "הלוקח", "בהמה", "מחברו", "מערב", "יו\"ט", "אע\"פ", "שלא", "מסרה", "לו", "אלא", "ביו\"ט", "הרי", "היא", "כרגלי", "הלוקח", "והמוסר", "בהמה", "לרועה", "אע\"פ", "שלא", "מסרה", "לו", "אלא", "ביו\"ט", "הרי", "היא", "כרגלי", "הרועה"]
def context37ap16 : List String := ["דתנן", "ב\"ש", "אומרים", "אין", "מוציאין", "לא", "את", "הקטן", "ולא", "את", "הלולב", "ולא", "את", "ספר", "תורה", "לרה\"ר", "וב\"ה", "מתירין"]
def context37bp2 : List String := ["אפי'", "תימא", "ר'", "דוסא", "ולא", "קשיא", "כאן", "ברועה", "אחד", "כאן", "בשני", "רועים", "דיקא", "נמי", "דקתני", "לבנו", "או", "לרועה", "שמע", "מינה"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph17 ++ paragraph18 ++ paragraph21

def restricted (writing trade : Bool) := writing || trade
def safeguard (core discretionary sacred : Bool) := core || discretionary || sacred
def transferToShepherd (decidedAtStart delivered : Bool) := decidedAtStart && delivered
def moveBlocked (carryBlocked neededForCarry : Bool) := carryBlocked && neededForCarry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 34).take 1 = ["יצחק"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context37ap10.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context37ap12.drop 1).take 2 = ["יהושע", "אומר"]) else
  if p = «abaye» then decide ((context37ap13.drop 1).take 1 = ["אביי"]) else
  if p = «rav-pappa» then decide ((context37ap15.drop 1).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-dosa» then decide ((context37bp1.drop 5).take 2 = ["דוסא", "אומר"]) else
  if p = «abba-shaul» then decide ((context37bp1.drop 9).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem reasons (writing trade : Bool) :
    ((words.drop 2).take 3 = ["מאיגזרה", "שמא", "יכתוב:"] ∧
     (words.drop 15).take 4 = ["גזרה", "משום", "מקח", "וממכר:"]) ∧
    (restricted true trade = restricted writing true ∧ restricted false false = false) := by
  refine ⟨by decide, ?_⟩
  cases writing <;> cases trade <;> decide

theorem labels (core voluntary : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 19).take 7 = ["והני", "משום", "רשות", "איכא", "משום", "שבות", "ליכא"] ∧
     (words.drop 55).take 5 = ["אפי'", "שבות", "דמצוה", "נמי", "אסור:"]) ∧
    (safeguard core voluntary true = true ∧ safeguard false true false = true) := by
  refine ⟨by decide, ?_⟩
  cases core <;> cases voluntary <;> decide

theorem opening (listed : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 65).take 7 = ["משילין", "דרך", "ארובה", "ביו\"ט", "אבל", "לא", "בשבת"]) ∧
    ((listed || false) ≠ (listed || true) ↔ listed = false) := by
  refine ⟨by decide, ?_⟩
  cases listed <;> decide

theorem carrying (need : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context37ap16.drop 3).take 5 = ["אין", "מוציאין", "לא", "את", "הקטן"] ∧
     (words.drop 83).take 5 = ["אלא", "אהוצאה", "אבל", "אטלטול", "לא"] ∧
     (words.drop 88).take 6 = ["אטו", "טלטול", "לאו", "צורך", "הוצאה", "הוא:"]) ∧
    (moveBlocked true need ≠ moveBlocked false need ↔ need = true) := by
  refine ⟨by decide, ?_⟩
  cases need <;> decide

theorem delivery (handed : Bool) :
    ((words.drop 95).take 4 = ["הבהמה", "והכלים", "כרגלי", "הבעלים"] ∧
     (words.drop 99).take 5 = ["המוסר", "בהמתו", "לבנו", "או", "לרועה"]) ∧
    (transferToShepherd false handed = false ∧ transferToShepherd true handed = handed) := by
  refine ⟨by decide, ?_⟩
  cases handed <;> decide

theorem oneShepherd (one : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «abba-shaul» = true ∧
     (context37bp2.drop 6).take 6 = ["כאן", "ברועה", "אחד", "כאן", "בשני", "רועים"] ∧
     (words.drop 108).take 2 = ["גמ׳", "מתניתין"]) ∧
    (transferToShepherd one true ≠ transferToShepherd false true ↔ one = true) := by
  refine ⟨by decide, ?_⟩
  cases one <;> decide

end Talmud.FestivalRestrictionsAndTheShepherd
