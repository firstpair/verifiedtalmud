import VerifiedTalmud.Catalog
import VerifiedTalmud.FiveJerusalemMeasures
import VerifiedTalmud.TenLoavesOfEachKind
/-! 77b:6–7, 77b:8–9, 77b:10–12, 77b:13–15, 77b:16, 77b:25. Use one of every ten as the share. With ten loaves per kind, giving one from each gives exactly a tenth of the total and leaves nine per kind. Compare the Shavuot bread and the shewbread in tenths of an ephah per loaf. For every positive count the two proposed costs are different. Leaven and accompanying sacrifice favor the first source. Origin and crop year favor the second. Using the explicit one-tenth rate, a ten-tenths allocation supports ten loaves, twice as many as the other candidate rate. Use the ten-tenths leavened allocation. Matching it with the same amount of unleavened flour uniquely determines a total of two ephahs. Three unleavened kinds at one third of a tenth per loaf and one leavened kind at a full tenth give forty. Both halves consume ten tenths. Reserving one of each kind gives four and leaves thirty-six. Rav Yitzḥak bar Avdimi points to the spelling. Rava specifies tenths of an ephah. Keeping ten units fixed, only a unit of three third-tenths gives the leavened half of this offering. -/
namespace Talmud.FromTheTitheToFortyLoaves
open Catalog

set_option maxRecDepth 4096

def paragraph6 : List String := ["או", "כלך", "לדרך", "זו", "דנין", "תרומה", "הנאכלת", "במקום", "קדוש", "מתרומה", "הנאכלת", "במקום", "קדוש", "ואל", "תוכיח", "תרומת", "מעשר", "שנאכלת", "בכל", "מקום"]
def paragraph7 : List String := ["תלמוד", "לומר", "ממנו", "תרומה", "לה'", "וכתיב", "בתרומת", "מעשר", "ממנו", "תרומה", "לגזירה", "שוה"]
def paragraph8 : List String := ["למדנו", "לתרומה", "שהיא", "אחד", "מעשרה", "אבל", "איני", "יודע", "מכמה", "היא", "חלה", "הריני", "דן", "נאמר", "כאן", "לחם", "ונאמר", "להלן", "בשתי", "הלחם", "(ויקרא", "כג,", "יז)", "לחם", "מה", "להלן", "עשרון", "לחלה", "אף", "כאן", "עשרון", "לחלה"]
def paragraph9 : List String := ["או", "כלך", "לדרך", "זו", "נאמר", "כאן", "לחם", "ונאמר", "בלחם", "הפנים", "(ויקרא", "כד,", "ז)", "לחם", "מה", "להלן", "שני", "עשרונות", "אף", "כאן", "שני", "עשרונות"]
def paragraph10 : List String := ["נראה", "למי", "דומה", "דנין", "מנחה", "הבאה", "חמץ", "עם", "הזבח", "ממנחה", "הבאה", "חמץ", "עם", "הזבח", "ואל", "יוכיח", "לחם", "הפנים", "שאינו", "בא", "חמץ", "עם", "הזבח"]
def paragraph11 : List String := ["או", "כלך", "לדרך", "זו", "דנין", "מנחה", "הבאה", "מארץ", "וחוצה", "לארץ", "מן", "החדש", "ומן", "הישן", "ממנחה", "הבאה", "מארץ", "וחוצה", "לארץ", "מן", "החדש", "ומן", "הישן", "ואל", "יוכיחו", "שתי", "הלחם", "שאין", "באות", "אלא", "מן", "החדש", "ומן", "הארץ"]
def paragraph12 : List String := ["תלמוד", "לומר", "(ויקרא", "כג,", "יז)", "ממושבותיכם", "תביאו", "לחם", "תנופה", "שתים", "שאין", "תלמוד", "לומר", "תביאו", "ומה", "תלמוד", "לומר", "תביאו", "שכל", "מה", "שאתה", "מביא", "ממקום", "אחר", "הרי", "הוא", "כזה", "מה", "להלן", "עשרון", "לחלה", "אף", "כאן", "עשרון", "לחלה"]
def paragraph13 : List String := ["אי", "מה", "להלן", "שני", "עשרונות", "אף", "כאן", "שני", "עשרונות", "תלמוד", "לומר", "תהיינה"]
def paragraph14 : List String := ["למדנו", "עשרה", "לחמץ", "עשרה", "למצה", "מנין", "תלמוד", "לומר", "(ויקרא", "ז,", "יג)", "על", "חלות", "לחם", "חמץ"]
def paragraph15 : List String := ["נגד", "חמץ", "הבא", "מצה", "נמצאו", "עשרים", "עשרונות", "לחמי", "תודה", "עשרה", "לחמץ", "ועשרה", "למצה"]
def paragraph16 : List String := ["יכול", "עשרה", "שבמצה", "לא", "יהו", "כולן", "אלא", "ממין", "אחד", "תלמוד", "לומר", "(ויקרא", "ז,", "יב)", "אם", "על", "תודה", "יקריבנו", "והקריב", "על", "זבח", "התודה", "חלות", "מצות", "בלולות", "בשמן", "ורקיקי", "מצות", "משחים", "בשמן", "סלת", "מרבכת", "וגו'", "נמצאו", "שלשה", "עשרונים", "ושליש", "לכל", "מין", "ומין", "ושלש", "חלות", "לעשרון", "ונמצאו", "לחמי", "תודה", "ארבעים", "נוטל", "מהן", "ארבע", "ונותן", "לכהן", "והשאר", "נאכלים", "לבעלים"]
def paragraph25 : List String := ["אמר", "מר", "תלמוד", "לאמר", "תהיינה", "מאי", "תלמודא"]
def context77bp3 : List String := ["הריני", "דן", "נאמר", "כאן", "תרומה", "ונאמר", "בתרומת", "מעשר", "(במדבר", "יח,", "כד)", "תרומה", "מה", "להלן", "אחד", "מעשרה", "אף", "כאן", "אחד", "מעשרה"]
def context77bp5 : List String := ["נראה", "למי", "דומה", "דנין", "תרומה", "שאין", "אחריה", "תרומה", "מתרומה", "שאין", "אחריה", "תרומה", "ואל", "יוכיח", "בכורים", "שיש", "אחריהן", "תרומה"]
def context78ap1 : List String := ["אמר", "רב", "יצחק", "בר", "אבדימי", "תהיינה", "כתיב", "אימא", "עשרה", "קפיזי", "אמר", "רבא", "בעשרונות", "דבר", "הכתוב"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph25

open FiveJerusalemMeasures TenLoavesOfEachKind
def flourCost (perLoaf count : Nat) := perLoaf * count
def shares (kinds : Nat) := (kinds, ideal kinds - kinds)

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((context78ap1.drop 1).take 4 = ["רב", "יצחק", "בר", "אבדימי"]) else
  if p = «rava» then decide ((context78ap1.drop 10).take 3 = ["אמר", "רבא", "בעשרונות"]) else
  false

theorem share (k : Nat) :
    ((context77bp3.drop 12).take 8 = ["מה", "להלן", "אחד", "מעשרה", "אף", "כאן", "אחד", "מעשרה"] ∧
     (context77bp5.drop 3).take 5 = ["דנין", "תרומה", "שאין", "אחריה", "תרומה"] ∧
     (words.drop 4).take 5 = ["דנין", "תרומה", "הנאכלת", "במקום", "קדוש"] ∧
     (words.drop 22).take 10 = ["ממנו", "תרומה", "לה'", "וכתיב", "בתרומת", "מעשר", "ממנו", "תרומה", "לגזירה", "שוה"]) ∧
    (10*(shares k).1 = ideal k ∧ (shares k).2 = 9*k) := by
  refine ⟨by decide, ?_⟩
  unfold shares ideal
  simp <;> omega

theorem sizes (n : Nat) :
    ((words.drop 56).take 8 = ["מה", "להלן", "עשרון", "לחלה", "אף", "כאן", "עשרון", "לחלה"] ∧
     (words.drop 78).take 8 = ["מה", "להלן", "שני", "עשרונות", "אף", "כאן", "שני", "עשרונות"]) ∧
    (flourCost 1 n < flourCost 2 n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [flourCost] <;> omega

theorem choice (n : Nat) :
    ((words.drop 89).take 6 = ["דנין", "מנחה", "הבאה", "חמץ", "עם", "הזבח"] ∧
     (words.drop 116).take 7 = ["מארץ", "וחוצה", "לארץ", "מן", "החדש", "ומן", "הישן"] ∧
     (words.drop 170).take 8 = ["מה", "להלן", "עשרון", "לחלה", "אף", "כאן", "עשרון", "לחלה"]) ∧
    (flourCost 2 n = 10 ↔ flourCost 1 (2*n) = 10 ∧ n = 5) := by
  refine ⟨by decide, ?_⟩
  unfold flourCost
  omega

theorem equalHalves (e : Nat) :
    ((words.drop 178).take 5 = ["אי", "מה", "להלן", "שני", "עשרונות"] ∧
     (words.drop 190).take 6 = ["למדנו", "עשרה", "לחמץ", "עשרה", "למצה", "מנין"] ∧
     (words.drop 205).take 4 = ["נגד", "חמץ", "הבא", "מצה"]) ∧
    (tenths e = 10 + 10 ↔ e = 2) := by
  refine ⟨by decide, ?_⟩
  unfold tenths
  omega

theorem allocation :
    ((words.drop 251).take 10 = ["נמצאו", "שלשה", "עשרונים", "ושליש", "לכל", "מין", "ומין", "ושלש", "חלות", "לעשרון"] ∧
     (words.drop 261).take 9 = ["ונמצאו", "לחמי", "תודה", "ארבעים", "נוטל", "מהן", "ארבע", "ונותן", "לכהן"]) ∧
    (thirdTenths 2 = 3*10 + 10*3 ∧ ideal 4 = 40 ∧ shares 4 = (4,36)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem unit (u : Nat) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 275).take 5 = ["תלמוד", "לאמר", "תהיינה", "מאי", "תלמודא"]) ∧
    (10*u = thirdTenths 1 ↔ u = 3) := by
  refine ⟨by decide, ?_⟩
  unfold thirdTenths tenths
  omega

end Talmud.FromTheTitheToFortyLoaves
