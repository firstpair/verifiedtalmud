import VerifiedTalmud.Catalog
/-! 89b:1–3, 89b:4–5, 89b:6–7, 89b:11. Lost time suffices either way. Helpers isolate enhancement, but even striking against a rock may slightly sweeten the fruit. Salt adds another food as bread does. Heating grapes without an addition leaves this particular objection absent. Use Rava’s later distinction for tithing. With salt, taking a pair is decisive whether or not eating was stipulated. Under the first teaching completed over the page, appearances support providing visible feed despite exemption from muzzling liability. Rabbi Shimon ben Yoḥai specifies vetch. -/
namespace Talmud.RoastingSaltingAndTreading
open Catalog

def paragraph1 : List String := ["לאכשורי", "גברא", "לא", "קמיבעיא", "לן", "כי", "קמיבעיא", "לן", "לאכשורי", "פירא", "מאי", "ת\"ש", "פועלין", "אוכלין", "ענבים", "בראשי", "אומניות", "שלהם", "ובלבד", "שלא", "יהבהבו", "באור"]
def paragraph2 : List String := ["התם", "משום", "ביטול", "מלאכה", "כי", "קא", "מיבעיא", "לן", "היכא", "דאיכא", "אשתו", "ובניו", "מאי"]
def paragraph3 : List String := ["ת\"ש", "לא", "יהבהב", "באור", "ויאכל", "ולא", "יכמור", "באדמה", "ויאכל", "ולא", "יפריך", "ע\"ג", "הסלע", "ויאכל", "אבל", "מפריך", "על", "יד", "על", "יד", "ואוכל", "התם", "משום", "ביטול", "מלאכה", "הכי", "נמי", "מסתברא", "דאי", "ס\"ד", "משום", "מתוקי", "פירא", "סלע", "מאי", "מתוקי", "פירא", "איכא", "אי", "אפשר", "דלא", "ממתיק", "פורתא"]
def paragraph4 : List String := ["ת\"ש", "פועלין", "שהיו", "עודרים", "בתאנים", "וגודרים", "בתמרים", "ובוצרים", "בענבים", "ומוסקין", "בזיתים", "הרי", "אלו", "אוכלים", "ופטורים", "שהתורה", "זיכתה", "להם", "בפיתם", "לא", "יאכלו", "אלא", "אם", "כן", "נטלו", "רשות", "מבעה\"ב", "ולא", "יספות", "במלח", "ויאכל"]
def paragraph5 : List String := ["מלח", "ודאי", "כענבים", "ודבר", "אחר", "דמי"]
def paragraph6 : List String := ["ולא", "יספות", "במלח", "ויאכל", "ורמינהו", "השוכר", "את", "הפועל", "לעדר", "ולקשקש", "תחת", "הזיתים", "הרי", "זה", "לא", "יאכל", "שכרו", "לבצור", "שכרו", "למסוק", "שכרו", "ללקט", "הרי", "זה", "אוכל", "ופטור", "שהתורה", "זיכתה", "להן", "קצץ", "אחת", "ואחת", "יאכל", "שתים", "שתים", "לא", "יאכל", "וסופת", "במלח", "ויאכל"]
def paragraph7 : List String := ["אהייא", "אילימא", "אסיפא", "כיון", "דקצץ", "כל", "היכי", "דבעי", "ליכול", "אלא", "לאו", "ארישא"]
def paragraph11 : List String := ["תנו", "רבנן", "פרות", "המרכסות", "בתבואה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph11
def context89ap13 : List String := ["איבעיא", "להו", "פועל", "מהו", "שיהבהב", "באור", "ויאכל", "מי", "הוי", "כענבים", "ודבר", "אחר", "או", "לא", "תא", "שמע", "רשאי", "בעה\"ב", "להשקות", "פועלים", "יין", "כדי", "שלא", "יאכלו", "ענבים", "הרבה", "רשאין", "פועלין", "לטבל", "פיתם", "בציר", "כדי", "שיאכלו", "ענבים", "הרבה"]
def context89bp9 : List String := ["אלא", "אמר", "רבא", "בין", "בארץ", "בין", "בחוצה", "לארץ", "חדא", "לא", "קבעא", "ספיתא", "תרתי", "קבעא", "ספיתא", "קצץ", "בין", "ספת", "ובין", "לא", "ספת", "אחת", "אחת", "אוכל", "שתים", "שתים", "לא", "יאכל", "לא", "קצץ", "ולא", "ספת", "אוכל", "שתים", "שתים", "ספת", "אחת", "אחת", "אוכל", "שתים", "שתים", "לא", "יאכל", "ואע\"ג", "דנטל", "רשות", "מבעה\"ב", "דאיטביל", "להו", "למעשר", "וקבעא", "ספיתא"]
def context90ap1 : List String := ["והדשות", "בתרומה", "ומעשר", "אינו", "עובר", "משום", "בל", "תחסום", "אבל", "מפני", "מראית", "העין", "מביא", "בול", "מאותו", "המין", "ותולה", "לה", "בטרסקלין", "שבפיה", "ר\"ש", "בן", "יוחאי", "אומר", "מביא", "כרשינים", "ותולה", "לה", "שהכרשינים", "יפות", "לה", "מן", "הכל"]
def objection (lostTime betterFruit : Bool) := lostTime || betterFruit
def addition (bread salt : Bool) := bread || salt
def fixedMeal (stipulated salt paired : Bool) := (stipulated || salt) && paired
def feed (legalDuty appearances : Bool) := legalDuty || appearances
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context89bp9.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((context90ap1.drop 20).take 6 = ["ר\"ש", "בן", "יוחאי", "אומר", "מביא", "כרשינים"]) else
  false

theorem roasting (better : Bool) :
    ((words.drop 8).take 3 = ["לאכשורי", "פירא", "מאי"] ∧
     (words.drop 30).take 4 = ["היכא", "דאיכא", "אשתו", "ובניו"] ∧
     (words.drop 73).take 5 = ["אי", "אפשר", "דלא", "ממתיק", "פורתא"]) ∧
    (((context89ap13.drop 2).take 5 = ["פועל", "מהו", "שיהבהב", "באור", "ויאכל"]) ∧ (objection true better = true ∧ objection false better = better)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases better <;> decide

theorem salt  :
    ((words.drop 96).take 3 = ["בפיתם", "לא", "יאכלו"] ∧
     (words.drop 109).take 2 = ["מלח", "ודאי"]) ∧
    (addition false true = addition true false ∧ addition false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem pairs (deal pair : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 152).take 3 = ["וסופת", "במלח", "ויאכל"] ∧
     (words.drop 158).take 6 = ["כיון", "דקצץ", "כל", "היכי", "דבעי", "ליכול"]) ∧
    (fixedMeal deal true pair = pair) := by
  refine ⟨by decide, ?_⟩
  cases deal <;> cases pair <;> decide

theorem visibleFood  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 169).take 3 = ["פרות", "המרכסות", "בתבואה"]) ∧
    (((context90ap1.drop 3).take 9 = ["אינו", "עובר", "משום", "בל", "תחסום", "אבל", "מפני", "מראית", "העין"]) ∧ (feed false true = true ∧ feed false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoastingSaltingAndTreading
