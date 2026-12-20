import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 106a:8–9, 106a:10–11, 106a:12, 106a:23. In Rav Kahana’s question to Rav Ashi take private availability as given. An accompanying type or one lacking frankincense still fails even when both of the later conditions are granted. Contrast the single log with three and require removal of a handful. Model these as cumulative restrictions on the remaining doubt. For the fixed single vessel in the ensuing baraita, sum Rabbi Yehuda HaNasi’s separate contingencies and compare with the Sages’ one offering of sixty tenths. In Abaye’s challenge to Rava, perhaps the whole quantity is obligatory. Treat the suggested use as fuel separately from offering a second portion as a sacrifice. The model assumes the permission in that reply. -/
namespace Talmud.WhichMealOfferingWasSpecified
open Catalog

def paragraph8 : List String := ["כי", "קא", "מסתפקא", "ליה", "באה", "בגלל", "עצמה", "באה", "בגלל", "זבח", "לא", "מסתפקא", "ליה"]
def paragraph9 : List String := ["כי", "קא", "מסתפקא", "ליה", "טעונה", "לבונה", "שאינה", "טעונה", "לבונה", "לא", "מסתפקא", "ליה"]
def paragraph10 : List String := ["כי", "קא", "מסתפקא", "ליה", "באה", "בלוג", "באה", "בשלשה", "לוגין", "לא", "מסתפקא", "ליה"]
def paragraph11 : List String := ["כי", "קא", "מסתפקא", "ליה", "טעונה", "קמיצה", "שאינה", "טעונה", "קמיצה", "לא", "קא", "מסתפקא", "ליה:"]
def paragraph12 : List String := ["פירשתי", "מנחה", "של", "עשרונים:"]
def paragraph23 : List String := ["ליקטר", "חובה", "ברישא", "דנדבה", "היכי", "מקטר", "לה"]
def context106ap5 : List String := ["אמר", "ליה", "רב", "כהנא", "לרב", "אשי", "והא", "איכא", "לספוקה", "במנחת", "נסכים", "דאמר", "רבא", "מתנדב", "אדם", "מנחת", "נסכים", "בכל", "יום"]
def context106ap7 : List String := ["באה", "בגלל", "יחיד", "באה", "בגלל", "ציבור", "לא", "מסתפקא", "ליה"]
def context106ap13 : List String := ["תנו", "רבנן", "פירשתי", "מנחה", "וקבעתי", "בכלי", "אחד", "של", "עשרונים", "ואיני", "יודע", "מה", "פירשתי", "יביא", "מנחה", "של", "ששים", "עשרונים", "דברי", "חכמים", "רבי", "אומר", "יביא", "מנחות", "של", "עשרונים", "מאחד", "ועד", "ששים", "שהן", "אלף", "ושמונה", "מאות", "ושלשים"]
def context106ap18 : List String := ["אמר", "ליה", "אביי", "לרבא", "לרבנן", "דאמרי", "מותר", "לערב", "חובה", "בנדבה", "הא", "בעינן", "שני", "קמצים", "דקמיץ", "והדר", "קמיץ"]
def context106ap21 : List String := ["ואקטורי", "היכי", "מקטר", "ליקטר", "נדבה", "ברישא", "דחובה", "היכי", "מקטר", "לה", "דלמא", "כולה", "חובה", "היא", "וחסרו", "להו", "שירים"]
def context106bp1 : List String := ["ודלמא", "כולה", "חובה", "היא", "וכל", "שהוא", "ממנו", "לאישים", "הרי", "הוא", "בבל", "תקטירו"]
def context106bp2 : List String := ["אמר", "ר'", "יהודה", "בריה", "דרבי", "שמעון", "בן", "פזי", "דמסיק", "להו", "לשום", "עצים", "וכרבי", "אליעזר", "דתניא", "רבי", "אליעזר", "אומר", "(ויקרא", "ב,", "יב)", "לריח", "ניחוח", "אי", "אתה", "מעלה", "אבל", "אתה", "מעלה", "לשום", "עצים"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph23

def candidate (personal independent incense singleLog handful : Bool) :=
  personal && independent && incense && singleLog && handful
def series : Nat → Nat
  | 0 => 0
  | n + 1 => series n + (n + 1)
def secondUse (allRequired asFuel : Bool) := !allRequired || asFuel

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context106ap5.drop 0).take 4 = ["אמר", "ליה", "רב", "כהנא"]) else
  if p = «rav-ashi» then decide ((context106ap5.drop 4).take 2 = ["לרב", "אשי"]) else
  if p = «rabi» then decide ((context106ap13.drop 20).take 9 = ["רבי", "אומר", "יביא", "מנחות", "של", "עשרונים", "מאחד", "ועד", "ששים"]) else
  if p = «abaye» then decide ((context106ap18.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rava» then decide ((context106ap18.drop 3).take 1 = ["לרבא"]) else
  false

theorem accompaniment (i f : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-ashi» = true ∧
     (context106ap7.drop 0).take 3 = ["באה", "בגלל", "יחיד"] ∧
     (words.drop 4).take 3 = ["באה", "בגלל", "עצמה"] ∧
     (words.drop 17).take 2 = ["טעונה", "לבונה"]) ∧
    (candidate true i f true true = false ↔ i = false ∨ f = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

theorem remainingTests (l h : Bool) :
    ((words.drop 29).take 2 = ["באה", "בלוג"] ∧
     (words.drop 41).take 2 = ["טעונה", "קמיצה"]) ∧
    (candidate true true true l h = true ↔ l = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

theorem numbers :
    (inPassage «rabi» = true ∧
     (words.drop 50).take 4 = ["פירשתי", "מנחה", "של", "עשרונים:"]) ∧
    (series 60 = 1830 ∧ series 60 - 60 = 1770) := by
  refine ⟨by decide, ?_⟩
  decide

theorem order (allReq : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context106ap21.drop 3).take 3 = ["ליקטר", "נדבה", "ברישא"] ∧
     (context106bp1.drop 0).take 4 = ["ודלמא", "כולה", "חובה", "היא"] ∧
     (context106bp2.drop 8).take 4 = ["דמסיק", "להו", "לשום", "עצים"] ∧
     (words.drop 54).take 7 = ["ליקטר", "חובה", "ברישא", "דנדבה", "היכי", "מקטר", "לה"]) ∧
    (secondUse allReq false ≠ secondUse allReq true ↔ allReq = true) := by
  refine ⟨by decide, ?_⟩
  cases allReq <;> decide

end Talmud.WhichMealOfferingWasSpecified
