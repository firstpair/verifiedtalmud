import VerifiedTalmud.Catalog
/-! 92b:11–17. Test the first reconciliation of the mishna with Rabbi Hoshaya. Assume the worker has a proprietary right to eat. Adults consent, while feeding one’s own young children gives no title to their distress. Only the dependent slave case changes with maintenance. Read the unfinished challenge with its continuation. For a minor slave who is not fed, the second answer makes waiver turn on the disputed authority to require labor without maintenance. Rabbi Yoḥanan takes the affirmative branch associated with the baraita. -/
namespace Talmud.MaintenanceAndConsentToWaiver
open Catalog

def paragraph11 : List String := ["תא", "שמע", "קוצץ", "אדם", "על", "ידי", "עצמו", "על", "ידי", "בנו", "ובתו", "הגדולים", "על", "ידי", "עבדו", "ושפחתו", "הגדולים", "ועל", "ידי", "אשתו", "מפני", "שיש", "בהן", "דעת", "אבל", "אינו", "קוצץ", "לא", "על", "ידי", "בנו", "ובתו", "הקטנים", "ולא", "על", "ידי", "עבדו", "ושפחתו", "הקטנים", "ולא", "על", "ידי", "בהמתו", "מפני", "שאין", "בהן", "דעת"]
def paragraph12 : List String := ["קא", "סלקא", "דעתך", "במעלה", "להן", "מזונות", "אי", "אמרת", "בשלמא", "משל", "שמים", "הוא", "אוכל", "משום", "הכי", "אינו", "קוצץ", "אלא", "אי", "אמרת", "משלו", "הוא", "אוכל", "קטנים", "נמי", "נקוץ", "להו"]
def paragraph13 : List String := ["הכא", "במאי", "עסקינן", "בשאין", "מעלה", "להן", "מזונות", "אי", "הכי", "גדולים", "נמי", "גדולים", "ידעי", "וקא", "מחלי"]
def paragraph14 : List String := ["והא", "תנא", "ר'", "הושעיא", "קוצץ", "אדם", "על", "ידי", "עצמו", "ועל", "ידי", "אשתו", "אבל", "לא", "על", "ידי", "בהמתו", "ועל", "ידי", "בנו", "ובתו", "הגדולים", "אבל", "לא", "ע\"י", "בנו", "ובתו", "הקטנים", "וקוצץ", "ע\"י", "עבדו", "ושפחתו", "הכנענים", "בין", "גדולים", "ובין", "קטנים"]
def paragraph15 : List String := ["מאי", "לאו", "אידי", "ואידי", "במעלה", "להן", "מזונות", "ובהא", "קא", "מיפלגי", "דמר", "סבר", "משלו", "הוא", "אוכל", "ומר", "סבר", "משל", "שמים", "הוא", "אוכל", "לא", "דכ\"ע", "משלו", "הוא", "אוכל", "ולא", "קשיא", "כאן", "בשאין", "מעלה", "להן", "מזונות", "וברייתא", "במעלה", "להן", "מזונות"]
def paragraph16 : List String := ["במאי", "אוקימתא", "במעלה", "להן", "מזונות", "אי", "הכי", "קטנים", "נמי", "נקוץ", "להו", "צערייהו", "דבנו", "ובתו", "הקטנים", "לא", "זכי", "ליה", "רחמנא"]
def paragraph17 : List String := ["במאי", "אוקימתא", "למתני'", "בשאין", "מעלה", "להן", "מזונות"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context92bp14 : List String := ["והא", "תנא", "ר'", "הושעיא", "קוצץ", "אדם", "על", "ידי", "עצמו", "ועל", "ידי", "אשתו", "אבל", "לא", "על", "ידי", "בהמתו", "ועל", "ידי", "בנו", "ובתו", "הגדולים", "אבל", "לא", "ע\"י", "בנו", "ובתו", "הקטנים", "וקוצץ", "ע\"י", "עבדו", "ושפחתו", "הכנענים", "בין", "גדולים", "ובין", "קטנים"]
def context93ap2 : List String := ["אלא", "אידי", "ואידי", "בשאין", "מעלה", "להן", "מזונות", "ובהא", "פליגי", "דמר", "סבר", "יכול", "ומר", "סבר", "אין", "יכול", "ורבי", "יוחנן", "דאמר", "יכול", "הרב", "שביק", "מתניתין", "ועביד", "כברייתא"]
def context93ap1 : List String := ["הניחא", "למאן", "דאמר", "אין", "הרב", "יכול", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "שפיר", "אלא", "למאן", "דאמר", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "מאי", "איכא", "למימר"]
def permission (consentingAdult dependentSlave fed mayRequire : Bool) :=
  consentingAdult || (dependentSlave && (fed || mayRequire))
def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((context92bp14.drop 2).take 2 = ["ר'", "הושעיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context93ap2.drop 16).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (d f : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 20).take 4 = ["מפני", "שיש", "בהן", "דעת"] ∧
     (words.drop 50).take 3 = ["במעלה", "להן", "מזונות"] ∧
     (words.drop 85).take 4 = ["גדולים", "ידעי", "וקא", "מחלי"] ∧
     (words.drop 122).take 4 = ["בין", "גדולים", "ובין", "קטנים"] ∧
     (words.drop 159).take 4 = ["וברייתא", "במעלה", "להן", "מזונות"] ∧
     (words.drop 174).take 4 = ["צערייהו", "דבנו", "ובתו", "הקטנים"]) ∧
    (permission true d f false = true ∧ permission false d f false = true ↔ d = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 182).take 7 = ["במאי", "אוקימתא", "למתני'", "בשאין", "מעלה", "להן", "מזונות"]) ∧
    (((context93ap1.drop 8).take 4 = ["עשה", "עמי", "ואיני", "זנך"] ∧ (context93ap2.drop 1).take 6 = ["אידי", "ואידי", "בשאין", "מעלה", "להן", "מזונות"]) ∧ (permission false true false m = m ∧ permission false false false m = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MaintenanceAndConsentToWaiver
