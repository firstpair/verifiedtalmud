import VerifiedTalmud.Catalog
/-! 37a:1, 37a:2, 37a:5, 37a:6, 37a:7. Start with Shmuel’s distinction. Both accounts that follow associate a service with the reading lesson alone. Test all combinations of the two possible services. Rav suggests supervision and Rabbi Yoḥanan the division of the text by accents. For an adult reviewing familiar material neither service is supplied in this model. Distinguish a child receiving supervision from a father receiving instruction. On this reading it is the person directly barred from receiving benefit whose supervision matters. Hold age fixed. Review still involves supervision, whereas the accents have been learned. This is the objection before considering a salary paid over several days. Use the watchman’s pay and corresponding liability. Test when a payment incorporated in the period of hire differs from an isolated day’s payment. -/
namespace Talmud.TeachingAndAncillaryPay
open Catalog

def paragraph1 : List String := ["הא", "קא", "משמע", "לן", "דאפילו", "במקום", "שנוטלין", "שכר", "על", "המקרא", "שרי", "למשקל", "על", "המדרש", "לא", "שרי", "למשקל"]
def paragraph2 : List String := ["מאי", "שנא", "מדרש", "דלא", "דכתיב", "(דברים", "ד,", "יד)", "ואותי", "צוה", "ה'", "בעת", "ההיא", "ללמד", "אתכם", "וכתיב", "(דברים", "ד,", "ה)", "ראה", "למדתי", "אתכם", "חוקים", "ומשפטים", "כאשר", "צוני", "ה'", "מה", "אני", "בחנם", "אף", "אתם", "נמי", "בחנם", "מקרא", "נמי", "בחנם"]
def paragraph5 : List String := ["אי", "בקטן", "אימא", "סיפא", "אבל", "מלמד", "את", "בניו", "מקרא", "קטן", "בר", "בנים", "הוא", "חסורי", "מחסרא", "והכי", "קתני", "לא", "ילמדנו", "מקרא", "בקטן", "אם", "היה", "גדול", "מלמדו", "לו", "ולבניו", "מקרא"]
def paragraph6 : List String := ["מיתיבי", "תינוקות", "לא", "קורין", "בתחילה", "בשבת", "אלא", "שונין", "בראשון", "בשלמא", "למאן", "דאמר", "שכר", "פיסוק", "טעמים", "היינו", "דאין", "קורין", "בתחילה", "בשבת", "אלא", "למאן", "דאמר", "שכר", "שימור", "אמאי", "אין", "קורין", "בתחילה", "בשבת", "ואמאי", "שונין", "בראשון", "הא", "איכא", "שכר", "שימור", "דשבת"]
def paragraph7 : List String := ["וליטעמיך", "שכר", "פיסוק", "בשבת", "מי", "אסור", "הבלעה", "היא", "והבלעה", "מישרא", "שרי", "דתניא", "השוכר", "את", "הפועל", "לשמור", "את", "התינוק", "לשמור", "את", "הפרה", "לשמור", "את", "הזרעים", "אין", "נותנין", "לו", "שכר", "שבת", "לפיכך"]
def context36bp9 : List String := ["מלמדו", "מדרש", "הלכות", "ואגדות", "אבל", "לא", "ילמדנו", "מקרא:", "מקרא", "מאי", "טעמא", "לא", "ילמדנו", "משום", "דקמהני", "ליה", "מדרש", "נמי", "קמהני", "ליה", "אמר", "שמואל", "במקום", "שנוטלין", "שכר", "על", "המקרא", "ואין", "נוטלין", "שכר", "על", "המדרש", "מאי", "פסקא"]
def context37ap3 : List String := ["רב", "אמר", "שכר", "שימור", "ורבי", "יוחנן", "אמר", "שכר", "פיסוק", "טעמים"]
def context37ap4 : List String := ["תנן", "לא", "ילמדנו", "מקרא", "בשלמא", "למאן", "דאמר", "שכר", "פיסוק", "טעמים", "היינו", "דלא", "ילמדנו", "אלא", "למאן", "דאמר", "שכר", "שימור", "גדול", "בר", "שימור", "הוא", "בקטן", "קתני"]
def context37bp1 : List String := ["אם", "אבדו", "אינו", "חייב", "באחריותן", "ואם", "היה", "שכיר", "שבת", "שכיר", "חדש", "שכיר", "שנה", "שכיר", "שבוע", "נותן", "לו", "שכר", "שבת", "לפיכך", "אם", "אבדו", "חייב", "באחריותן"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph6 ++ paragraph7

def paid (textLesson supervision child firstTime : Bool) :=
  textLesson && (if supervision then child else firstTime)
def dayWage (shabbat bundled : Bool) := !shabbat || bundled

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context36bp9.drop 20).take 2 = ["אמר", "שמואל"]) else
  if p = «rav» then decide ((context37ap3.drop 0).take 4 = ["רב", "אמר", "שכר", "שימור"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context37ap3.drop 4).take 6 = ["ורבי", "יוחנן", "אמר", "שכר", "פיסוק", "טעמים"]) else
  false

theorem localPractice (s c f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["דאפילו", "במקום", "שנוטלין", "שכר", "על", "המקרא"]) ∧
    (paid false s c f = false ∧ paid true s true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> cases f <;> decide

theorem free (t s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 44).take 10 = ["מה", "אני", "בחנם", "אף", "אתם", "נמי", "בחנם", "מקרא", "נמי", "בחנם"]) ∧
    (paid t s false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem ages (c f : Bool) :
    (inPassage «rav» = true ∧
     (context37ap4.drop 18).take 4 = ["גדול", "בר", "שימור", "הוא"] ∧
     (words.drop 75).take 7 = ["אם", "היה", "גדול", "מלמדו", "לו", "ולבניו", "מקרא"]) ∧
    (paid true true c f = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem review (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 83).take 8 = ["תינוקות", "לא", "קורין", "בתחילה", "בשבת", "אלא", "שונין", "בראשון"]) ∧
    (paid true s true true ≠ paid true s true false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem bundle (d : Bool) :
    ((context37bp1.drop 15).take 9 = ["נותן", "לו", "שכר", "שבת", "לפיכך", "אם", "אבדו", "חייב", "באחריותן"] ∧
     (words.drop 126).take 5 = ["הבלעה", "היא", "והבלעה", "מישרא", "שרי"] ∧
     (words.drop 144).take 6 = ["אין", "נותנין", "לו", "שכר", "שבת", "לפיכך"]) ∧
    (dayWage d true ≠ dayWage d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TeachingAndAncillaryPay
