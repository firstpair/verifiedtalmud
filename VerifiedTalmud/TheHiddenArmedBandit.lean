import VerifiedTalmud.Catalog
/-! 57a:14–15, 57a:16, 57a:17. Rabbi Ḥiyya bar Abba reports Rabbi Yoḥanan’s double payment for a false theft claim. A paid guardian needs an armed attack to excuse the loss here, but Abaye classifies that attack as robbery. Hold the false oath and discovery fixed. Rav Yosef points to concealment from people. Under that test the armed case can combine an excusing oath for the paid guardian with theft classification. The next baraita contrasts unpaid with paid guardians. Rav Yosef reads the distinction as one of breadth. Compare ordinary theft with a concealed armed attack, allowing his exception. -/
namespace Talmud.TheHiddenArmedBandit
open Catalog

def paragraph14 : List String := ["א\"ל", "הכא", "במאי", "עסקינן", "כגון", "שטוען", "טענת", "לסטים", "מזויין"]
def paragraph15 : List String := ["א\"ל", "ליסטים", "מזויין", "גזלן", "הוא"]
def paragraph16 : List String := ["א\"ל", "שאני", "אומר", "לסטים", "מזויין", "כיון", "דמיטמר", "מאינשי", "גנב", "הוא"]
def paragraph17 : List String := ["איתיביה"]
def context57ap13 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "ואת", "לא", "תסברא", "דשומר", "אבידה", "כשומר", "חנם", "דמי", "והא", "אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "הטוען", "טענת", "גנב", "באבידה", "משלם", "תשלומי", "כפל", "ואי", "ס\"ד", "שומר", "שכר", "הוי", "אמאי", "משלם", "תשלומי", "כפל", "קרנא", "בעי", "שלומי"]
def context57bp1 : List String := ["לא", "אם", "אמרת", "בשומר", "חנם", "שכן", "משלם", "תשלומי", "כפל", "תאמר", "בשומר", "שכר", "שאינו", "משלם", "תשלומי", "כפל"]
def context57bp3 : List String := ["א\"ל", "הכי", "קאמר", "לא", "אם", "אמרת", "בשומר", "חנם", "שכן", "משלם", "תשלומי", "כפל", "בכל", "טענותיו", "תאמר", "בשומר", "שכר", "שאינו", "משלם", "תשלומי", "כפל", "אלא", "בטוען", "טענת", "לסטים", "מזויין"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17

def doubleClaim (paid armed hidden thiefByConcealment : Bool) :=
  (!paid || armed) && (!armed || (thiefByConcealment && hidden))

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context57ap13.drop 0).take 2 = ["א\"ל", "אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context57ap13.drop 2).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context57ap13.drop 13).take 5 = ["אמר", "רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context57ap13.drop 18).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem robber (armed hidden : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["כגון", "שטוען", "טענת", "לסטים", "מזויין"] ∧
     (words.drop 10).take 4 = ["ליסטים", "מזויין", "גזלן", "הוא"]) ∧
    (doubleClaim true armed hidden false = false ∧ doubleClaim false false hidden false = true) := by
  refine ⟨by decide, ?_⟩
  cases armed <;> cases hidden <;> decide

theorem thief (armed hidden : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 5 = ["כיון", "דמיטמר", "מאינשי", "גנב", "הוא"]) ∧
    (doubleClaim true armed hidden true = true ↔ armed = true ∧ hidden = true) := by
  refine ⟨by decide, ?_⟩
  cases armed <;> cases hidden <;> decide

theorem comparison :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (context57bp1.drop 9).take 7 = ["תאמר", "בשומר", "שכר", "שאינו", "משלם", "תשלומי", "כפל"] ∧
     (context57bp3.drop 21).take 5 = ["אלא", "בטוען", "טענת", "לסטים", "מזויין"] ∧
     (words.drop 24).take 1 = ["איתיביה"]) ∧
    (doubleClaim false false true true = true ∧ doubleClaim true false true true = false ∧ doubleClaim true true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheHiddenArmedBandit
