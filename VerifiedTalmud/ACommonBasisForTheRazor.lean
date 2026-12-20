import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40a:10, 40a:11, 40a:12, 40a:13. Assume the two explicit sources and vary whether the third instance has an explicit source of the same kind. The target is a common requirement to shave with a razor. Bodily waving is special to the Levites in the comparison. It cannot be an objection from both sources regardless of the target. Now the nazirite has the distinguishing feature but the Levites do not. The argument combines the two while keeping their differences visible. The continuation has Rava of Barnish challenge Rav Ashi using a shared absence of a reduced offering for poverty. Among features absent in the target only one present in both sources supplies this type of objection. -/
namespace Talmud.ACommonBasisForTheRazor
open Catalog

def paragraph10 : List String := ["קתני", "וכולן", "שגילחו", "שלא", "בתער", "בשלמא", "גבי", "נזיר", "כתיב", "תער", "לא", "יעבור", "על", "ראשו", "וגבי", "לוים", "כתיב", "(במדבר", "ח,", "ז)", "והעבירו", "תער", "על", "כל", "בשרם", "אלא", "מצורע", "בתער", "מנלן"]
def paragraph11 : List String := ["וכ\"ת", "תיתי", "מלוים", "מה", "לוים", "שכן", "טעונין", "תגלחת", "ואין", "תגלחתן", "אלא", "בתער", "אף", "אני", "אביא", "את", "המצורע", "שהוא", "טעון", "תגלחת", "ואין", "תגלחתו", "אלא", "בתער", "איכא", "למיפרך", "מה", "ללוים", "שכן", "טעונין", "תנופה", "בגופם", "תאמר", "במצורע", "דלא"]
def paragraph12 : List String := ["אלא", "תיתי", "מנזיר", "מה", "לנזיר", "שכן", "קרבנו", "טעון", "לחם", "תאמר", "במצורע", "דלא", "אלא", "מחדא", "לא", "אתיא", "תיתי", "מתרויהון"]
def paragraph13 : List String := ["מהי", "תיתי", "תיתי", "מלוים", "מה", "ללוים", "שכן", "טעונין", "תנופה", "בגופן", "נזיר", "יוכיח", "מה", "לנזיר", "שכן", "קרבנו", "טעון", "לחם", "לוים", "יוכיחו"]
def context40ap8 : List String := ["תנן", "התם", "שלשה", "מגלחין", "ותגלחתן", "מצוה", "נזיר", "ומצורע", "ולוים", "וכולן", "שגילחו", "שלא", "בתער", "או", "ששיירו", "שתי", "שערות", "לא", "עשו", "ולא", "כלום"]
def context40ap14 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהם", "שהן", "טעונין", "תגלחת", "ותגלחתן", "בתער", "אף", "אני", "אביא", "את", "המצורע", "שהוא", "טעון", "תגלחת", "ותגלחתו", "בתער"]
def context40ap15 : List String := ["א\"ל", "רבא", "מברניש", "לרב", "אשי", "וליפרוך", "מה", "להצד", "השוה", "שבהן", "שכן"]
def context40bp1 : List String := ["אין", "קרבנו", "בדלות", "תאמר", "במצורע", "שקרבנו", "בדלות"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def shared (levite nazir : Bool) := levite && nazir
def obstacle (levite nazir target : Bool) := shared levite nazir && !target

def inPassage (p : Person) : Bool :=
  if p = «rava-of-barnish» then decide ((context40ap15.drop 1).take 2 = ["רבא", "מברניש"]) else
  if p = «rav-ashi» then decide ((context40ap15.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem explicit (third : Bool) :
    ((context40ap8.drop 2).take 4 = ["שלשה", "מגלחין", "ותגלחתן", "מצוה"] ∧
     (words.drop 6).take 8 = ["גבי", "נזיר", "כתיב", "תער", "לא", "יעבור", "על", "ראשו"] ∧
     (words.drop 25).take 4 = ["אלא", "מצורע", "בתער", "מנלן"]) ∧
    ((shared true true && !third) = true ↔ third = false) := by
  refine ⟨by decide, ?_⟩
  cases third <;> decide

theorem waving (t : Bool) :
    ((words.drop 55).take 6 = ["מה", "ללוים", "שכן", "טעונין", "תנופה", "בגופם"]) ∧
    (obstacle true false t = false ∧ shared true false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem bread (t : Bool) :
    ((words.drop 67).take 6 = ["מה", "לנזיר", "שכן", "קרבנו", "טעון", "לחם"] ∧
     (words.drop 80).take 2 = ["תיתי", "מתרויהון"]) ∧
    (obstacle false true t = false ∧ shared false true ≠ shared true true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem commonChallenge (l n : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     (context40ap14.drop 12).take 8 = ["הצד", "השוה", "שבהם", "שהן", "טעונין", "תגלחת", "ותגלחתן", "בתער"] ∧
     (context40bp1.drop 0).take 3 = ["אין", "קרבנו", "בדלות"] ∧
     (words.drop 92).take 2 = ["נזיר", "יוכיח"] ∧
     (words.drop 100).take 2 = ["לוים", "יוכיחו"]) ∧
    (obstacle l n false = true ↔ l = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

end Talmud.ACommonBasisForTheRazor
