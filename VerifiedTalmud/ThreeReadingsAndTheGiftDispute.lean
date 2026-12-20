import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20a:3, 20a:5, 20a:12. The last spelling argument adds a gratuitous gift to the two earlier readings, a foothold in land and bestowal of favor. Keep the three readings distinct from how later teachers apply them. True marks the resident and the gift, false the foreigner and the sale. Rabbi Meir admits either transfer to either recipient. Rabbi Yehuda retains the written pairings. The objection follows the stories of Rabban Shimon ben Gamliel and of Rabbi Akiva seeing the wife of Turnus Rufus. The corner explanation permits an unplanned encounter to be distinguished from deliberate looking. -/
namespace Talmud.ThreeReadingsAndTheGiftDispute
open Catalog

def paragraph3 : List String := ["ואכתי", "מיבעי", "ליה", "דהכי", "אמר", "רחמנא", "לא", "תתן", "להם", "מתנת", "של", "חנם", "אם", "כן", "לימא", "קרא", "לא", "תחינם", "מאי", "לא", "תחנם", "שמע", "מינה", "כולהו"]
def paragraph5 : List String := ["ומתנת", "חנם", "גופה", "תנאי", "היא", "דתניא", "(דברים", "יד,", "כא)", "לא", "תאכלו", "כל", "נבילה", "לגר", "אשר", "בשעריך", "תתננה", "ואכלה", "או", "מכור", "לנכרי", "אין", "לי", "אלא", "לגר", "בנתינה", "ולעובד", "כוכבים", "במכירה", "לגר", "במכירה", "מנין", "תלמוד", "לומר", "תתננה", "או", "מכור"]
def paragraph12 : List String := ["ולאסתכולי", "מי", "שרי", "מיתיבי", "(דברים", "כג,", "י)", "ונשמרת", "מכל", "דבר", "רע", "שלא", "יסתכל", "אדם", "באשה", "נאה", "ואפילו", "פנויה", "באשת", "איש", "ואפי'", "מכוערת"]
def context20ap1 : List String := ["דאמר", "קרא", "(דברים", "ז,", "ב)", "לא", "תחנם", "לא", "תתן", "להם", "חנייה", "בקרקע", "האי", "לא", "תחנם", "מיבעי", "ליה", "דהכי", "קאמר", "רחמנא", "לא", "תתן", "להם", "חן"]
def context20ap6 : List String := ["לעובד", "כוכבים", "בנתינה", "מנין", "תלמוד", "לומר", "תתננה", "ואכלה", "או", "מכור", "לנכרי", "נמצא", "אתה", "אומר", "אחד", "גר", "ואחד", "עובד", "כוכבים", "בין", "בנתינה", "בין", "במכירה", "דברי", "ר'", "מאיר", "רבי", "יהודה", "אומר", "דברים", "ככתבן", "לגר", "בנתינה", "ולעובד", "כוכבים", "במכירה"]
def context20ap10 : List String := ["מיתיבי", "מעשה", "ברשב\"ג", "שהיה", "על", "גבי", "מעלה", "בהר", "הבית", "וראה", "עובדת", "כוכבים", "אחת", "נאה", "ביותר", "אמר", "(תהלים", "קד,", "כד)", "מה", "רבו", "מעשיך", "ה'", "ואף", "ר\"ע", "ראה", "אשת", "טורנוסרופוס", "הרשע", "רק", "שחק", "ובכה", "רק", "שהיתה", "באה", "מטיפה", "סרוחה", "שחק", "דעתידה", "דמגיירא", "ונסיב", "לה", "בכה", "דהאי", "שופרא", "בלי", "עפרא"]
def context20bp3 : List String := ["קרן", "זוית", "הואי:"]
def words : List String := paragraph3 ++ paragraph5 ++ paragraph12

def permitted (meir resident gift : Bool) := meir || (resident == gift)
def gaze (intentional : Bool) := intentional

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context20ap6.drop 25).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context20ap6.drop 26).take 2 = ["רבי", "יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context20ap10.drop 2).take 1 = ["ברשב\"ג"]) else
  if p = «rabbi-akiva» then decide ((context20ap10.drop 24).take 1 = ["ר\"ע"]) else
  if p = «wife-of-turnus-rufus» then decide ((context20ap10.drop 26).take 2 = ["אשת", "טורנוסרופוס"]) else
  false

theorem readings :
    ((context20ap1.drop 7).take 5 = ["לא", "תתן", "להם", "חנייה", "בקרקע"] ∧
     (context20ap1.drop 20).take 4 = ["לא", "תתן", "להם", "חן"] ∧
     (words.drop 6).take 6 = ["לא", "תתן", "להם", "מתנת", "של", "חנם"] ∧
     (words.drop 18).take 6 = ["מאי", "לא", "תחנם", "שמע", "מינה", "כולהו"]) ∧
    ((["חנייה","חן","מתנת של חנם"] : List String).eraseDups.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem choice (resident gift : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 5 = ["לגר", "בנתינה", "ולעובד", "כוכבים", "במכירה"] ∧
     (words.drop 53).take 3 = ["לגר", "במכירה", "מנין"]) ∧
    (permitted true resident gift ≠ permitted false resident gift ↔ resident ≠ gift) := by
  refine ⟨by decide, ?_⟩
  cases resident <;> cases gift <;> decide

theorem sight (seen intended : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «wife-of-turnus-rufus» = true ∧
     (context20bp3.drop 0).take 3 = ["קרן", "זוית", "הואי:"] ∧
     (words.drop 61).take 3 = ["ולאסתכולי", "מי", "שרי"] ∧
     (words.drop 72).take 5 = ["שלא", "יסתכל", "אדם", "באשה", "נאה"]) ∧
    ((seen && gaze intended) = true ↔ seen = true ∧ intended = true) := by
  refine ⟨by decide, ?_⟩
  cases seen <;> cases intended <;> decide

end Talmud.ThreeReadingsAndTheGiftDispute
