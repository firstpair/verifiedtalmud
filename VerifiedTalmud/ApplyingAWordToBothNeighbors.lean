import VerifiedTalmud.Catalog
/-! 19a:1, 19a:9, 19a:15, 19a:22. The sons of Aaron occur at the page break. Compare Rabbi Shimon’s two-sided reading with the Rabbis’ requirement from taking the handful onward. Hold fixed a preceding preparation and a following priestly service. Test the ownership condition alone. A qualified substitute fails it in the special case, even if comparing ordinary slaughter directly to sprinkling was disputed. The paired goats defeat requiring both words. The next objection narrows the reading of Rav to statute as sufficient on its own. For bare word markers classify exactly where the initial and final readings differ. The following line singles out the groats and oil. Treat the flags as membership in those ingredient classes. Compare a blanket requirement with the explicit selection. -/
namespace Talmud.ApplyingAWordToBothNeighbors
open Catalog

def paragraph1 : List String := ["הכהנים", "מקרא", "נדרש", "לפניו", "ולאחריו"]
def paragraph9 : List String := ["וכי", "תימא", "אין", "דנין", "אפשר", "משאי", "אפשר", "גלי", "רחמנא", "ביוה\"כ", "(ויקרא", "טז,", "יא)", "ושחט", "את", "פר", "החטאת", "אשר", "לו", "מכלל", "דשחיטה", "בעלמא", "לא", "בעינן", "בעלים"]
def paragraph15 : List String := ["והרי", "יוה\"כ", "דלא", "כתיב", "ביה", "אלא", "חוקה", "ותנן", "שני", "שעירי", "יוה\"כ", "מעכבין", "זה", "את", "זה", "אלא", "או", "תורה", "או", "חוקה"]
def paragraph22 : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "ב,", "טז)", "מגרשה", "ומשמנה"]
def context18bp15 : List String := ["ורבי", "שמעון", "בני", "אהרן"]
def context19ap10 : List String := ["אמר", "רב", "כל", "מקום", "שנאמר", "תורה", "וחוקה", "אינו", "אלא", "לעכב", "קא", "ס\"ד", "תרתי", "בעיא", "כדכתיב", "(במדבר", "יט,", "ב)", "זאת", "חוקת", "התורה"]
def context18bp14 : List String := ["מ\"ט", "דרבנן", "אמר", "קרא", "(ויקרא", "ב,", "א)", "ויצק", "עליה", "שמן", "ונתן", "עליה", "לבונה", "והביאה", "אל", "בני", "אהרן", "הכהן", "וקמץ", "מקמיצה", "ואילך", "מצות", "כהונה", "לימד", "על", "יציקה", "ובלילה", "שכשירה", "בזר"]
def context19ap8 : List String := ["אי", "מה", "סמיכה", "בבעלים", "אף", "שחיטה", "בבעלים", "ההוא", "לא", "מצית", "אמרת", "ק\"ו", "ומה", "זריקה", "דעיקר", "כפרה", "לא", "בעיא", "בעלים", "שחיטה", "דלאו", "עיקר", "כפרה", "לא", "כ\"ש"]
def context19ap16 : List String := ["והרי", "שאר", "קרבנות", "דכתיב", "בהו", "תורה", "ולא", "מעכבי", "תורה", "בעיא", "חוקה", "וחוקה", "לא", "בעיא", "תורה"]
def context19ap17 : List String := ["והא", "תורה", "וחוקה", "קא", "אמר", "ה\"ק", "אף", "על", "גב", "דכתיב", "תורה", "אי", "כתיבא", "חוקה", "אין", "ואי", "לא", "לא"]
def context19bp1 : List String := ["גרש", "ושמן", "מעכבין", "ואין", "דבר", "אחר", "מעכב"]
def words : List String := paragraph1 ++ paragraph9 ++ paragraph15 ++ paragraph22

def reading (both earlier : Bool) := !earlier || both
def ownerRule (special own : Bool) := !special || own
def originalTest (law statute : Bool) := law && statute
def finalTest (_law statute : Bool) := statute
def partNeeded (grain oil : Bool) := grain || oil

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context18bp15.drop 0).take 2 = ["ורבי", "שמעון"]) else
  if p = «aaron» then decide ((context18bp15.drop 2).take 2 = ["בני", "אהרן"]) else
  if p = «rav» then decide ((context19ap10.drop 0).take 5 = ["אמר", "רב", "כל", "מקום", "שנאמר"]) else
  false

theorem scope (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «aaron» = true ∧
     (context18bp14.drop 19).take 4 = ["מקמיצה", "ואילך", "מצות", "כהונה"] ∧
     (words.drop 0).take 5 = ["הכהנים", "מקרא", "נדרש", "לפניו", "ולאחריו"]) ∧
    (reading true e ≠ reading false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem owner (o : Bool) :
    ((context19ap8.drop 13).take 6 = ["זריקה", "דעיקר", "כפרה", "לא", "בעיא", "בעלים"] ∧
     (words.drop 18).take 12 = ["ושחט", "את", "פר", "החטאת", "אשר", "לו", "מכלל", "דשחיטה", "בעלמא", "לא", "בעינן", "בעלים"]) ∧
    (ownerRule true o ≠ ownerRule false o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem statute (l s : Bool) :
    (inPassage «rav» = true ∧
     (context19ap16.drop 8).take 7 = ["תורה", "בעיא", "חוקה", "וחוקה", "לא", "בעיא", "תורה"] ∧
     (context19ap17.drop 11).take 7 = ["אי", "כתיבא", "חוקה", "אין", "ואי", "לא", "לא"] ∧
     (words.drop 38).take 12 = ["שני", "שעירי", "יוה\"כ", "מעכבין", "זה", "את", "זה", "אלא", "או", "תורה", "או", "חוקה"]) ∧
    (originalTest l s ≠ finalTest l s ↔ l = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem particularText (g o l : Bool) :
    (inPassage «rav» = true ∧
     (context19bp1.drop 0).take 7 = ["גרש", "ושמן", "מעכבין", "ואין", "דבר", "אחר", "מעכב"] ∧
     (words.drop 50).take 4 = ["שאני", "התם", "דאמר", "קרא"] ∧
     (words.drop 57).take 2 = ["מגרשה", "ומשמנה"]) ∧
    (partNeeded g o ≠ finalTest l true ↔ g = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases o <;> cases l <;> decide

end Talmud.ApplyingAWordToBothNeighbors
