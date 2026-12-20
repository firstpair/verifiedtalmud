import VerifiedTalmud.Catalog
/-! 44a:8, 44a:11, 44a:12, 44a:15. Among the three final cases in Rabbi Yirmeya’s series, group the two with alternate reports and keep the resident alien separate. Record only the comparison for this sale question. The reserved rights questions remain independent. The discussion with Rabbi Zerika entertains inducement to sell voluntarily as the concern. On the proposed premise that necessity deters sale, the cases differ exactly when necessity differs. The writer calls himself Ami bar Natan. For the stated flight to the army, he permits recovery of money when neither legal forum can recover the person. Test that sufficient condition alone. The proposed distinction counts each additional day of lost observance in the comparison between Rabbi Yehoshua ben Levi and Reish Lakish. No multiplier for the penalty follows from the count alone. -/
namespace Talmud.TheClaimAfterAnIrrecoverableLoss
open Catalog

def paragraph8 : List String := ["מכרו", "חוץ", "ממלאכתו", "מהו", "חוץ", "מן", "המצות", "מהו", "חוץ", "משבתות", "וימים", "טובים", "מהו", "לגר", "תושב", "לישראל", "מומר", "מהו", "לכותי", "מהו", "פשוט", "מיהא", "חדא", "גר", "תושב", "הרי", "הוא", "כעובד", "כוכבים", "כותי", "וישראל", "מומר", "אמרי", "לה", "כעובד", "כוכבים", "ואמרי", "לה", "כישראל:"]
def paragraph11 : List String := ["ודילמא", "ה\"מ", "בית", "דכיון", "דלא", "סגי", "ליה", "בלא", "בית", "לא", "אתי", "לזבוניה", "אבל", "עבדא", "דסגי", "ליה", "בלא", "עבדא", "אתי", "לזבוניה", "או", "לא"]
def paragraph12 : List String := ["שלח", "להו", "ר'", "אמי", "מיני", "אמי", "בר", "נתן", "תורה", "יוצאה", "לכל", "ישראל", "עבד", "שהפיל", "עצמו", "לגייסות", "ואין", "רבו", "יכול", "להוציאו", "לא", "בדיני", "ישראל", "ולא", "בדיני", "עובדי", "כוכבים", "מותר", "ליטול", "את", "דמיו", "וכותב", "ומעלה", "בערכאות", "של", "עובדי", "כוכבים", "מפני", "שהוא", "כמציל", "מידם"]
def paragraph15 : List String := ["ודלמא", "שאני", "עבד", "דכל", "יומא", "ויומא", "מפקע", "ליה", "ממצות"]
def context44ap7 : List String := ["בעי", "ר'", "ירמיה", "מכרו", "לשלשים", "יום", "מהו", "תא", "שמע", "דאמר", "רב", "המוכר", "עבדו", "לפרהנג", "עובד", "כוכבים", "יצא", "לחירות", "התם", "בפרהנג", "עובד", "כוכבים", "שאינה", "חוזרת"]
def context44ap10 : List String := ["א\"ל", "ר'", "ירמיה", "לרבי", "זריקא", "פוק", "עיין", "במכילתיך", "נפק", "דק", "ואשכח", "דתניא", "המוכר", "ביתו", "לעובד", "כוכבים", "דמיו", "אסורין", "ועובד", "כוכבים", "שאנס", "ביתו", "של", "ישראל", "ואין", "בעליו", "יכול", "להוציאו", "לא", "בדיני", "ישראל", "ולא", "בדיני", "עובדי", "כוכבים", "מותר", "ליטול", "את", "דמיו", "וכותב", "ומעלה", "בערכאות", "שלהן", "מפני", "שהוא", "כמציל", "מידם"]
def context44ap13 : List String := ["א\"ר", "יהושע", "בן", "לוי", "המוכר", "עבדו", "לעובד", "כוכבים", "קונסים", "אותו", "עד", "מאה", "בדמיו"]
def context44ap14 : List String := ["דוקא", "או", "לאו", "דוקא", "ת\"ש", "דאמר", "ריש", "לקיש", "המוכר", "בהמה", "גסה", "לעובד", "כוכבים", "קונסים", "אותו", "עד", "עשר'", "בדמיה"]
def context44ap9 : List String := ["בעו", "מיניה", "מרבי", "אמי", "עבד", "שהפיל", "עצמו", "לגייסות", "ואין", "רבו", "יכול", "להוציאו", "לא", "בדיני", "ישראל", "ולא", "בדיני", "עובדי", "כוכבים", "מהו", "שיטול", "את", "דמיו"]
def words : List String := paragraph8 ++ paragraph11 ++ paragraph12 ++ paragraph15

def classified (resident report : Bool) := resident || report
def danger (indispensable : Bool) := !indispensable
def recovery (firstForum secondForum : Bool) := !firstForum && !secondForum

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context44ap7.drop 2).take 2 = ["ירמיה", "מכרו"]) else
  if p = «rabbi-ammi» then decide ((words.drop 66).take 3 = ["אמי", "בר", "נתן"]) else
  if p = «rabbi-zerika» then decide ((context44ap10.drop 3).take 2 = ["לרבי", "זריקא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((context44ap13.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context44ap14.drop 5).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem versions (r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 13).take 7 = ["לגר", "תושב", "לישראל", "מומר", "מהו", "לכותי", "מהו"] ∧
     (words.drop 23).take 6 = ["גר", "תושב", "הרי", "הוא", "כעובד", "כוכבים"] ∧
     (words.drop 36).take 3 = ["ואמרי", "לה", "כישראל:"]) ∧
    (classified r true = classified r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem analogy (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-zerika» = true ∧
     (context44ap10.drop 18).take 6 = ["ועובד", "כוכבים", "שאנס", "ביתו", "של", "ישראל"] ∧
     (words.drop 43).take 8 = ["דלא", "סגי", "ליה", "בלא", "בית", "לא", "אתי", "לזבוניה"] ∧
     (words.drop 51).take 10 = ["אבל", "עבדא", "דסגי", "ליה", "בלא", "עבדא", "אתי", "לזבוניה", "או", "לא"]) ∧
    (danger a ≠ danger b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem answer (x y : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (context44ap9.drop 0).take 4 = ["בעו", "מיניה", "מרבי", "אמי"] ∧
     (words.drop 65).take 4 = ["מיני", "אמי", "בר", "נתן"] ∧
     (words.drop 81).take 11 = ["לא", "בדיני", "ישראל", "ולא", "בדיני", "עובדי", "כוכבים", "מותר", "ליטול", "את", "דמיו"] ∧
     (words.drop 100).take 2 = ["כמציל", "מידם"]) ∧
    (recovery x y = true ↔ x = false ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem daily (days perDay : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 103).take 8 = ["שאני", "עבד", "דכל", "יומא", "ויומא", "מפקע", "ליה", "ממצות"]) ∧
    (0 < perDay → days * perDay < (days+1) * perDay) := by
  refine ⟨by decide, ?_⟩
  intro h
  rw [Nat.add_mul, Nat.one_mul]
  omega

end Talmud.TheClaimAfterAnIrrecoverableLoss
