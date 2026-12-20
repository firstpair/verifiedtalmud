import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 113a:1, 113a:9, 113a:12. At the deadline the employer is expected to remember. Combine Rabbi Asi’s timely demand with Abaye’s continuing demand and Rav Ḥama bar Ukva’s corresponding additional day. Count completed claim periods from zero. Shmuel allows an authorized agent to seize outside. The competing reading permits entry by the agent, while denying even outside seizure to the creditor personally. After Rav Yosef’s objection and the reply attributed alternatively to Rav Pappa son of Rav Naḥman or son of Rav Yosef, the next challenge groups the agent with the debtor. The answer groups him with the creditor for entry, preserving Shmuel’s distinction. -/
namespace Talmud.TheWageDeadlineAndTheCourtAgent
open Catalog

def paragraph1 : List String := ["אבל", "מטא", "זמן", "חיוביה", "רמי", "אנפשיה", "ומידכר"]
def paragraph9 : List String := ["אי", "משום", "הא", "לא", "איריא", "ה\"ק", "המלוה", "את", "חבירו", "לא", "ימשכננו", "אלא", "בב\"ד", "מכלל", "דבב\"ד", "ממשכנים", "ובעל", "חוב", "אפי'", "נתוחי", "נמי", "לא", "שלא", "יכנס", "לביתו", "ליטול", "משכונו"]
def paragraph12 : List String := ["ת\"ש", "ממשמע", "שנאמר", "(דברים", "כד,", "יא)", "בחוץ", "תעמוד", "איני", "יודע", "שהאיש", "אשר", "אתה", "נושה", "בו", "יוציא", "אלא", "מה", "תלמוד", "לומר", "(דברים", "כד,", "יא)", "והאיש", "לרבות", "שליח", "בית", "דין", "מאי", "לאו", "שליח", "בית", "דין", "כלוה"]
def context113ap3 : List String := ["אם", "יש", "עדים", "שתבעו", "הרי", "זה", "נשבע", "ונוטל:", "והא", "קתבעו", "לקמן", "א\"ר", "אסי", "שתבעו", "בזמנו", "ודלמא", "לבתר", "הכי", "פרע", "אמר", "אביי", "שתבעו", "כל", "זמנו"]
def context113ap4 : List String := ["ולעולם", "לא", "פרע", "ליה", "א\"ר", "חמא", "בר", "עוקבא", "כנגד", "אותו", "היום", "של", "תביעה:"]
def context113ap7 : List String := ["גמ׳", "אמר", "שמואל", "שליח", "ב\"ד", "מנתח", "נתוחי", "אין", "אבל", "משכוני", "לא", "והתנן", "המלוה", "את", "חבירו", "לא", "ימשכננו", "אלא", "בב\"ד", "מכלל", "דבב\"ד", "ממשכנין"]
def context113ap10 : List String := ["מתיב", "רב", "יוסף", "(דברים", "כד,", "ו)", "לא", "יחבל", "ריחים", "ורכב", "הא", "דברים", "אחרים", "חבל", "(דברים", "כד,", "יז)", "לא", "תחבל", "בגד", "אלמנה", "הא", "של", "אחרים", "תחבל", "מאן", "אי", "נימא", "בעל", "חוב", "הא", "כתיב", "(דברים", "כד,", "י)", "לא", "תבא", "אל", "ביתו", "לעבוט", "עבוטו", "אלא", "לאו", "שליח", "ב\"ד"]
def context113ap11 : List String := ["תרגמה", "רב", "פפא", "בריה", "דרב", "נחמן", "קמיה", "דרב", "יוסף", "ואמרי", "לה", "רב", "פפא", "בריה", "דרב", "יוסף", "קמיה", "דרב", "יוסף", "לעולם", "בבעל", "חוב", "ולעבור", "עליו", "בשני", "לאוין"]
def context112bp9 : List String := ["והא", "אמרת", "בעל", "הבית", "טרוד", "בפועליו", "הוא", "הני", "מילי", "מקמיה", "דלימטייה", "זמן", "חיוביה"]
def context113ap2 : List String := ["וכי", "שכיר", "עובר", "משום", "בל", "תגזול", "התם", "תרי", "חזקי", "הכא", "חדא", "חזקה", "גבי", "בעל", "הבית", "איכא", "תרי", "חזקי", "חדא", "דאין", "בעל", "הבית", "עובר", "משום", "(ויקרא", "יט,", "יג)", "בל", "תלין", "וחדא", "דאין", "שכיר", "משהא", "שכרו", "והכא", "חדא", "חזקה:"]
def context113bp1 : List String := ["לא", "שליח", "ב\"ד", "כמלוה"]
def words : List String := paragraph1 ++ paragraph9 ++ paragraph12

def protectedPeriod (attested : Bool) (daysAfter : Nat) := daysAfter ≤ if attested then 1 else 0
def canTake (court outside entryView : Bool) := court && (outside || entryView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-asi-wage-claims» then decide ((context113ap3.drop 11).take 2 = ["א\"ר", "אסי"]) else
  if p = «abaye» then decide ((context113ap3.drop 19).take 2 = ["אמר", "אביי"]) else
  if p = «rebbi-hamai-b-uqba» then decide ((context113ap4.drop 4).take 4 = ["א\"ר", "חמא", "בר", "עוקבא"]) else
  if p = «shmuel-(amora)» then decide ((context113ap7.drop 1).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context113ap10.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  if p = «rav-pappa-son-of-rav-nahman» then decide ((context113ap11.drop 1).take 5 = ["רב", "פפא", "בריה", "דרב", "נחמן"]) else
  if p = «rav-pappa-son-of-rav-yosef» then decide ((context113ap11.drop 11).take 5 = ["רב", "פפא", "בריה", "דרב", "יוסף"]) else
  false

theorem memory (d : Nat) :
    (inPassage «rabbi-asi-wage-claims» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rebbi-hamai-b-uqba» = true ∧
     (context112bp9.drop 2).take 5 = ["בעל", "הבית", "טרוד", "בפועליו", "הוא"] ∧
     (context113ap2.drop 29).take 5 = ["וחדא", "דאין", "שכיר", "משהא", "שכרו"] ∧
     (words.drop 0).take 7 = ["אבל", "מטא", "זמן", "חיוביה", "רמי", "אנפשיה", "ומידכר"]) ∧
    ((protectedPeriod true d ∧ ¬protectedPeriod false d) ↔ d = 1) := by
  refine ⟨by decide, ?_⟩
  simp [protectedPeriod]
  omega

theorem seizure (outside broad : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 3 = ["מכלל", "דבב\"ד", "ממשכנים"] ∧
     (words.drop 23).take 6 = ["ובעל", "חוב", "אפי'", "נתוחי", "נמי", "לא"]) ∧
    (canTake false outside broad = false ∧ (canTake true outside true ≠ canTake true outside false ↔ outside = false)) := by
  refine ⟨by decide, ?_⟩
  cases outside <;> cases broad <;> decide

theorem outside (debtorSide : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa-son-of-rav-nahman» = true ∧
     inPassage «rav-pappa-son-of-rav-yosef» = true ∧
     (context113bp1.drop 0).take 4 = ["לא", "שליח", "ב\"ד", "כמלוה"] ∧
     (words.drop 57).take 11 = ["והאיש", "לרבות", "שליח", "בית", "דין", "מאי", "לאו", "שליח", "בית", "דין", "כלוה"]) ∧
    (canTake true false debtorSide = debtorSide ∧ canTake true true debtorSide = true) := by
  refine ⟨by decide, ?_⟩
  cases debtorSide <;> decide

end Talmud.TheWageDeadlineAndTheCourtAgent
