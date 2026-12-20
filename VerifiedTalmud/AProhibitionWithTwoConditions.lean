import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40b:1, 40b:3, 40b:4–6, 40b:7–8. Rava of Barnish asks Rav Ashi about the shared absence of a reduced offering. A target with a reduced option differs from both sources even when shaving is shared. Represent Rabbi Eliezer’s added plucking case by destruction without the shaving condition. Compare only razor, scissors and the described plucking instruments. In the prohibition on shaving the beard take scissors to lack destruction and plucking to lack shaving. This identifies the relevant instrument before discussing the exception for purification. The question allows other tools to fulfill the duty. The response adds a textual redundancy argument. With the razor accepted either way, the two possible sets of methods differ precisely if an alternative also works. -/
namespace Talmud.AProhibitionWithTwoConditions
open Catalog

def paragraph1 : List String := ["אין", "קרבנו", "בדלות", "תאמר", "במצורע", "שקרבנו", "בדלות"]
def paragraph3 : List String := ["אמר", "ליה", "ההוא", "אליבא", "דרבנן", "הא", "אליבא", "דר'", "אליעזר", "דתנן", "ואינו", "חייב", "עד", "שילקטנו", "בתער", "ר'", "אליעזר", "אומר", "אפילו", "ליקטו", "במלקט", "וברהיטני", "חייב"]
def paragraph4 : List String := ["מאי", "טעמייהו", "דרבנן", "דתניא", "(ויקרא", "יד,", "ט)", "זקנו", "מה", "ת\"ל", "לפי", "שנאמר", "(ויקרא", "כא,", "ה)", "ופאת", "זקנם", "לא", "יגלחו", "יכול", "אפילו", "מצורע", "כן", "ת\"ל", "זקנו"]
def paragraph5 : List String := ["ומנלן", "דבתער", "דתניא", "ופאת", "זקנם", "לא", "יגלחו", "יכול", "אפילו", "גילחו", "במספרים", "יהא", "חייב", "ת\"ל", "(ויקרא", "יט,", "כז)", "ולא", "תשחית"]
def paragraph6 : List String := ["יכול", "ליקטו", "במלקט", "וברהיטני", "יהא", "חייב", "ת\"ל", "ופאת", "זקנם", "לא", "יגלחו", "הא", "כיצד", "איזהו", "גילוח", "שיש", "בו", "השחתה", "הוי", "אומר", "זה", "תער"]
def paragraph7 : List String := ["ממאי", "דילמא", "לעולם", "אפילו", "ליקטו", "במלקט", "וברהיטני", "נמי", "מצוה", "קעביד", "והא", "קאתי", "לאשמועינן", "דאפילו", "בתער", "לא", "מיחייב", "עליה"]
def paragraph8 : List String := ["אמרי", "אי", "ס\"ד", "כי", "עביד", "נמי", "במלקט", "וברהיטני", "שפיר", "דמי", "לישתוק", "קרא", "מיניה", "ואנא", "אמינא", "ומה", "גבי", "נזיר", "דאיסורא", "קא", "עביד", "אפ\"ה", "מחייב", "הכא", "דמצוה", "לא", "כל", "שכן"]
def context40ap15 : List String := ["א\"ל", "רבא", "מברניש", "לרב", "אשי", "וליפרוך", "מה", "להצד", "השוה", "שבהן", "שכן"]
def context40bp2 : List String := ["אמר", "ליה", "רבא", "בר", "משרשיא", "לרבא", "האי", "תנא", "מעיקרא", "אמר", "ללמדו", "ממצורע", "אי", "אפשר", "שאין", "דנין", "קל", "מחמור", "להחמיר", "עליו", "והדר", "אמר", "נילף", "מדינא", "ומדינא", "נמי", "לא", "יליף"]
def context40ap14 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהם", "שהן", "טעונין", "תגלחת", "ותגלחתן", "בתער", "אף", "אני", "אביא", "את", "המצורע", "שהוא", "טעון", "תגלחת", "ותגלחתו", "בתער"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

inductive Tool where
  | razor | scissors | plucker
  deriving DecidableEq
def cuts (t : Tool) := decide (t ≠ .plucker)
def destroys (t : Tool) := decide (t ≠ .scissors)
def both (t : Tool) := cuts t && destroys t

def inPassage (p : Person) : Bool :=
  if p = «rava-of-barnish» then decide ((context40ap15.drop 1).take 2 = ["רבא", "מברניש"]) else
  if p = «rav-ashi» then decide ((context40ap15.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rava-bar-mesharshiyya» then decide ((context40bp2.drop 2).take 3 = ["רבא", "בר", "משרשיא"]) else
  if p = «rava» then decide ((context40bp2.drop 5).take 1 = ["לרבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 23).take 7 = ["אליעזר", "אומר", "אפילו", "ליקטו", "במלקט", "וברהיטני", "חייב"]) else
  false

theorem reducedOffering (noDiscount : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     (context40ap14.drop 15).take 5 = ["שהן", "טעונין", "תגלחת", "ותגלחתן", "בתער"] ∧
     (words.drop 0).take 7 = ["אין", "קרבנו", "בדלות", "תאמר", "במצורע", "שקרבנו", "בדלות"]) ∧
    ((noDiscount && true) ≠ (noDiscount && false) ↔ noDiscount = true) := by
  refine ⟨by decide, ?_⟩
  cases noDiscount <;> decide

theorem schools (t : Tool) :
    (inPassage «rava-bar-mesharshiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 3 = ["ההוא", "אליבא", "דרבנן"] ∧
     (words.drop 25).take 5 = ["אפילו", "ליקטו", "במלקט", "וברהיטני", "חייב"]) ∧
    (destroys t ≠ both t ↔ t = .plucker) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem razor (t : Tool) :
    ((words.drop 53).take 2 = ["ת\"ל", "זקנו"] ∧
     (words.drop 62).take 6 = ["יכול", "אפילו", "גילחו", "במספרים", "יהא", "חייב"] ∧
     (words.drop 87).take 9 = ["איזהו", "גילוח", "שיש", "בו", "השחתה", "הוי", "אומר", "זה", "תער"]) ∧
    (both t = true ↔ t = .razor) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem permission (other : Bool) :
    ((words.drop 103).take 3 = ["נמי", "מצוה", "קעביד"] ∧
     (words.drop 124).take 3 = ["לישתוק", "קרא", "מיניה"]) ∧
    (((true,other) = (true,false)) ↔ other = false) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

end Talmud.AProhibitionWithTwoConditions
