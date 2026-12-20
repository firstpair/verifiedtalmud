import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4b:1, 4b:2–4, 4b:8–9, 4b:10–12. The preceding side begins with the omer and names the nazirite’s guilt offering. This line adds the guilt offering in purification. Compare failure of an enabling purpose with the broader fact of failing to achieve an intended end. Test the proposed filters of individual ownership, independent purpose and absence of fixed time. Each failure separately excludes a case in this scope model. Either public ownership or a fixed date already suffices for the omer. The heirs’ offerings illustrate the distinction. Encode the initial answer as excluding enabling cases from possible posthumous performance, with the fixed qualification provisionally applied to every such case. Rabbi Yehuda son of Rabbi Shimon ben Pazi cites the burnt and peace offerings. Rav Pappa restricts Rabbi Yirmeya’s exclusion to fixed enabling requirements. This changes exactly the nonfixed enabling cases. -/
namespace Talmud.TwoKindsOfEnablingOfferings
open Catalog

def paragraph1 : List String := ["ואשם", "מצורע", "ששחטן", "שלא", "לשמן", "פסולין", "הואיל", "ובאו", "להכשיר", "ולא", "הכשירו"]
def paragraph2 : List String := ["תנן", "כל", "המנחות", "שנקמצו", "שלא", "לשמן", "כשירות", "אלא", "שלא", "עלו", "לבעלים", "לשום", "חובה", "חוץ", "ממנחת", "חוטא", "ומנחת", "קנאות", "ואם", "איתא", "ליתני", "נמי", "חוץ", "ממנחת", "העומר"]
def paragraph3 : List String := ["כי", "קתני", "באה", "יחיד", "באה", "צבור", "לא", "קתני", "כי", "תני", "באה", "בגלל", "עצמה", "באה", "בגלל", "זבח", "לא", "קתני"]
def paragraph4 : List String := ["כי", "קתני", "הנך", "שאין", "קבוע", "להן", "זמן", "הא", "דקבוע", "לה", "זמן", "לא", "קתני:"]
def paragraph8 : List String := ["מאי", "שנא", "אשם", "נזיר", "ואשם", "מצורע", "דבאו", "להכשיר", "ולא", "הכשירו", "הני", "נמי", "באו", "לכפרה", "ולא", "כפרו"]
def paragraph9 : List String := ["א\"ר", "ירמיה", "מצינו", "שחלק", "הכתוב", "בין", "מכפרים", "ובין", "מכשירין", "מכפרין", "אית", "בהו", "דאתו", "לאחר", "מיתה", "מכשירין", "לית", "בהו", "דאתו", "לאחר", "מיתה", "דתנן", "האשה", "שהביאה", "חטאתה", "ומתה", "יביאו", "יורשין", "עולתה", "עולתה", "ומתה", "לא", "יביאו", "יורשין", "חטאתה"]
def paragraph10 : List String := ["מתקיף", "לה", "ר'", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי", "מכשירין", "נמי", "מי", "לית", "בהו", "דאתו", "לאחר", "מיתה", "והתנן", "המפריש", "מעות", "לנזירותו", "לא", "נהנין", "ולא", "מועלין", "מפני", "שראויין", "לבא", "כולן", "שלמים"]
def paragraph11 : List String := ["מת", "והיו", "לו", "מעות", "סתומין", "יפלו", "לנדבה", "מפורשין", "דמי", "חטאת", "יוליך", "לים", "המלח", "לא", "נהנין", "ולא", "מועלין", "דמי", "עולה", "יביא", "בהן", "עולה", "ומועלין", "בהן"]
def paragraph12 : List String := ["דמי", "שלמים", "יביא", "בהן", "שלמים", "ונאכלין", "ליום", "אחד", "ואין", "טעונין", "לחם", "והא", "עולה", "ושלמים", "דנזיר", "דמכשירים", "נינהו", "וקא", "אתו", "לאחר", "מיתה"]
def context4ap21 : List String := ["אמר", "רב", "מנחת", "העומר", "שקמצה", "שלא", "לשמה", "פסולה", "הואיל", "ובאת", "להתיר", "ולא", "התירה", "וכן", "אתה", "אומר", "באשם", "נזיר"]
def context4bp13 : List String := ["אמר", "רב", "פפא", "הכי", "קא", "אמר", "ר'", "ירמיה", "לא", "מצינו", "הכשר", "קבוע", "דבא", "לאחר", "מיתה", "ודנזיר", "הכשר", "שאינו", "קבוע", "הוא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

def ineffective (enabling achieved : Bool) := enabling && !achieved
def listed (individual independent fixedTime : Bool) :=
  individual && independent && !fixedTime
def survives (enabling fixed : Bool) := !(enabling && fixed)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context4ap21.drop 0).take 4 = ["אמר", "רב", "מנחת", "העומר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 84).take 2 = ["ירמיה", "מצינו"]) else
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((words.drop 121).take 3 = ["יהודה", "בריה", "דר'"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 124).take 3 = ["שמעון", "בן", "פזי"]) else
  if p = «rav-pappa» then decide ((context4bp13.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem enabling (e a : Bool) :
    (inPassage «rav» = true ∧
     (context4ap21.drop 13).take 5 = ["וכן", "אתה", "אומר", "באשם", "נזיר"] ∧
     (words.drop 0).take 11 = ["ואשם", "מצורע", "ששחטן", "שלא", "לשמן", "פסולין", "הואיל", "ובאו", "להכשיר", "ולא", "הכשירו"]) ∧
    (ineffective e a ≠ (!a) ↔ e = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem omission (i a t : Bool) :
    ((words.drop 31).take 5 = ["ליתני", "נמי", "חוץ", "ממנחת", "העומר"] ∧
     (words.drop 38).take 6 = ["באה", "יחיד", "באה", "צבור", "לא", "קתני"] ∧
     (words.drop 61).take 6 = ["הא", "דקבוע", "לה", "זמן", "לא", "קתני:"]) ∧
    (listed false a t = false ∧ listed i a true = false ∧ listed i false t = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> cases t <;> decide

theorem afterDeath (e : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 77).take 6 = ["הני", "נמי", "באו", "לכפרה", "ולא", "כפרו"] ∧
     (words.drop 85).take 7 = ["מצינו", "שחלק", "הכתוב", "בין", "מכפרים", "ובין", "מכשירין"]) ∧
    (survives e true = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem counterexample (e f : Bool) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-pappa» = true ∧
     (context4bp13.drop 8).take 7 = ["לא", "מצינו", "הכשר", "קבוע", "דבא", "לאחר", "מיתה"] ∧
     (context4bp13.drop 15).take 5 = ["ודנזיר", "הכשר", "שאינו", "קבוע", "הוא"] ∧
     (words.drop 118).take 9 = ["מתקיף", "לה", "ר'", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי"] ∧
     (words.drop 165).take 5 = ["דמי", "עולה", "יביא", "בהן", "עולה"] ∧
     (words.drop 183).take 10 = ["והא", "עולה", "ושלמים", "דנזיר", "דמכשירים", "נינהו", "וקא", "אתו", "לאחר", "מיתה"]) ∧
    (survives e true ≠ survives e f ↔ e = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.TwoKindsOfEnablingOfferings
