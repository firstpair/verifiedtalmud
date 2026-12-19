import VerifiedTalmud.Catalog
/-! 42b:1, 42b:8–9, 42b:10, 42b:11–12, 42b:13. Separate valuation error from preferences for location. At equal value only the more permissive position reported in Shmuel’s name allows the latter objection. Take the special delegation rule derived from teruma. Principal and agent are oppositely liable depending on faithful execution. Under the stated hermeneutic a second independently written exception blocks extension of the first. Beit Shammai use the extra wording for intent. Beit Hillel require an act, leaving room to include action through another. The next answer pairs it with slaughter or sale by another. Replacing the second text restores the same bar to generalization. -/
namespace Talmud.AgencyAndSpecificExceptions
open Catalog

def paragraph1 : List String := ["הא", "דטעו", "הא", "דלא", "טעו", "אי", "דלא", "טעו", "מאי", "יכולים", "למחות", "יכולים", "למחות", "ברוחות"]
def paragraph8 : List String := ["והדתניא", "שליח", "שלא", "עשה", "שליחותו", "שליח", "מעל", "עשה", "שליחותו", "בעל", "הבית", "מעל", "כי", "עשה", "שליחותו", "דבעל", "הבית", "בעל", "הבית", "מיהא", "מעל", "אמאי", "נימא", "אין", "שליח", "לדבר", "עבירה"]
def paragraph9 : List String := ["שאני", "מעילה", "דילפא", "חטא", "חטא", "מתרומה", "מה", "תרומה", "משוי", "שליח", "אף", "מעילה", "משוי", "שליח"]
def paragraph10 : List String := ["ונילף", "מינה", "משום", "דהוי", "מעילה", "ושליחות", "יד", "שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין", "מעילה", "הא", "דאמרן", "שליחות", "יד", "מאי", "היא"]
def paragraph11 : List String := ["דתניא", "(שמות", "כב,", "ח)", "על", "כל", "דבר", "פשע", "בש\"א", "לחייב", "על", "המחשבה", "כמעשה", "ובה\"א", "אינו", "חייב", "עד", "שישלח", "בו", "יד", "שנאמר", "אם", "לא", "שלח", "ידו", "וגו'"]
def paragraph12 : List String := ["אמרו", "ב\"ש", "לב\"ה", "והלא", "נאמר", "על", "כל", "דבר", "פשע", "אמרו", "להם", "ב\"ה", "לב\"ש", "והלא", "נאמר", "(שמות", "כב,", "י)", "אם", "לא", "שלח", "ידו", "במלאכת", "רעהו", "אמרו", "ב\"ש", "לב\"ה", "א\"כ", "על", "כל", "דבר", "פשע", "למה", "לי", "שיכול", "אין", "לי", "אלא", "הוא", "אמר", "לעבדו", "ולשלוחו", "מנין", "ת\"ל", "על", "כל", "דבר", "פשע"]
def paragraph13 : List String := ["הניחא", "לב\"ה", "אלא", "לב\"ש", "דמוקמי", "ליה", "להאי", "קרא", "במחשבה", "כמעשה"]

def words : List String := paragraph1 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def context42ap9 : List String := ["א\"ר", "נחמן", "אמר", "שמואל", "יתומים", "שבאו", "לחלוק", "בנכסי", "אביהם", "בית", "דין", "מעמידים", "להם", "אפוטרופוס", "ובוררים", "להם", "חלק", "יפה", "ואם", "הגדילו", "יכולים", "למחות", "ורב", "נחמן", "דידיה", "אמר", "אם", "הגדילו", "אינם", "יכולים", "למחות", "דא\"כ", "מה", "כח", "בית", "דין", "יפה"]
def context42ap10 : List String := ["ומי", "אית", "ליה", "לרב", "נחמן", "אם", "כן", "מה", "כח", "בית", "דין", "יפה", "והתנן", "שום", "הדיינים", "שפיחתו", "שתות", "או", "הותירו", "שתות", "מכרן", "בטל", "רבן", "שמעון", "בן", "גמליאל", "אומר", "מכרן", "קיים", "(ואמר", "רבן", "שמעון", "בן", "גמליאל)", "א\"כ", "מה", "כח", "ב\"ד", "יפה", "ואמר", "רב", "הונא", "בר", "חיננא", "אמר", "רב", "נחמן", "הלכה", "כדברי", "חכמים"]
def context42ap11 : List String := ["לא", "קשיא"]
def context43ap1 : List String := ["נילף", "מיניה", "משום", "דהוה", "מעילה", "טביחה", "ומכירה", "שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין", "מעילה", "הא", "דאמרן", "טביחה", "ומכירה", "מאי", "היא", "אמר", "קרא", "(שמות", "כא,", "לז)", "וטבחו", "או", "מכרו", "מה", "מכירה", "ע\"י", "אחר", "אף", "טביחה", "על", "ידי", "אחר"]
def complaint (error direction allowChoice : Bool) := error || (direction && allowChoice)
def misuse (obeyed : Bool) := (obeyed,!obeyed)
def teach (first second : Bool) := first && !second
def conversion (shammai intent action : Bool) := action || (shammai && intent)
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context42ap9.drop 22).take 4 = ["ורב", "נחמן", "דידיה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((context42ap9.drop 2).take 2 = ["אמר", "שמואל"]) else
  false

theorem compass  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 3 = ["יכולים", "למחות", "ברוחות"]) ∧
    (((context42ap10.drop 13).take 4 = ["שום", "הדיינים", "שפיחתו", "שתות"] ∧ (context42ap11.drop 0).take 2 = ["לא", "קשיא"]) ∧ (complaint false true true ≠ complaint false true false ∧ complaint true false false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem delegation (follows : Bool) :
    ((words.drop 15).take 6 = ["שליח", "שלא", "עשה", "שליחותו", "שליח", "מעל"] ∧
     (words.drop 43).take 4 = ["דילפא", "חטא", "חטא", "מתרומה"]) ∧
    ((misuse follows).1 ≠ (misuse follows).2) := by
  refine ⟨by decide, ?_⟩
  cases follows <;> decide

theorem twoTexts  :
    ((words.drop 67).take 6 = ["שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]) ∧
    (teach true true = false ∧ teach true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem deposit  :
    ((words.drop 89).take 4 = ["לחייב", "על", "המחשבה", "כמעשה"] ∧
     (words.drop 145).take 4 = ["אמר", "לעבדו", "ולשלוחו", "מנין"]) ∧
    (conversion true true false ≠ conversion false true false ∧ conversion false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem alternativePair  :
    ((words.drop 157).take 5 = ["לב\"ש", "דמוקמי", "ליה", "להאי", "קרא"]) ∧
    (((context43ap1.drop 4).take 7 = ["מעילה", "טביחה", "ומכירה", "שני", "כתובים", "הבאים", "כאחד"]) ∧ (teach true (false || true) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgencyAndSpecificExceptions
