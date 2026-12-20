import VerifiedTalmud.Catalog
/-! 6a:10, 6a:15. Rav Huna reports Shmuel’s ruling following Rabbi Yosei. In the ongoing discussion silence can serve. The disputed expressions admit two possible readings with different consequences, so the model leaves their meaning open. Keep delivery fixed. Compare permission to marry anyone in divorce with the language of freedom in manumission. The passage rejects both crossed applications. -/
namespace Talmud.AmbiguityAndMismatchedReleaseFormulas
open Catalog

def paragraph10 : List String := ["והכי", "קא", "מיבעי", "ליה", "הני", "לישני", "לקידושי", "קאמר", "לה", "או", "דילמא", "למלאכה", "קאמר", "לה", "תיקו:"]
def paragraph15 : List String := ["וכן", "בגירושין", "נתן", "לה", "גיטה", "ואמר", "לה", "הרי", "את", "משולחת", "הרי", "את", "מגורשת", "הרי", "את", "מותרת", "לכל", "אדם", "הרי", "היא", "מגורשת:", "פשיטא", "נתן", "לה", "גיטה", "ואמר", "לה", "לאשתו", "הרי", "את", "בת", "חורין"]
def context6ap8 : List String := ["דתנן", "היה", "מדבר", "עם", "אשה", "על", "עסקי", "גיטה", "וקידושיה", "ונתן", "לה", "גיטה", "וקידושיה", "ולא", "פירש", "ר'", "יוסי", "אומר", "דיו", "ר'", "יהודה", "אומר", "צריך", "לפרש", "ואמר", "רב", "הונא", "אמר", "שמואל", "הלכה", "כר'", "יוסי"]
def context6ap9 : List String := ["אמרי", "לעולם", "במדבר", "עמה", "על", "עסקי", "גיטה", "וקידושיה", "ואי", "דיהיב", "לה", "ושתיק", "ה\"נ", "הב\"ע", "דיהב", "לה", "ואמר", "לה", "בהני", "לישני"]
def context6bp1 : List String := ["לא", "אמר", "ולא", "כלום", "אמר", "לה", "לשפחתו", "הרי", "את", "מותרת", "לכל", "אדם", "לא", "אמר", "ולא", "כלום"]
def words : List String := paragraph10 ++ paragraph15

inductive Reading where
  | silent | betrothal | work
  deriving DecidableEq
open Reading
def signals (context : Bool) : Reading → Bool
  | silent => context
  | betrothal => true
  | work => false
def releases (wife divorceFormula : Bool) := wife == divorceFormula

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context6ap8.drop 16).take 3 = ["יוסי", "אומר", "דיו"]) else
  if p = «rav-huna» then decide ((context6ap8.drop 24).take 3 = ["ואמר", "רב", "הונא"]) else
  if p = «shmuel-(amora)» then decide ((context6ap8.drop 27).take 2 = ["אמר", "שמואל"]) else
  false

theorem unresolved (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context6ap9.drop 8).take 5 = ["ואי", "דיהיב", "לה", "ושתיק", "ה\"נ"] ∧
     (words.drop 4).take 11 = ["הני", "לישני", "לקידושי", "קאמר", "לה", "או", "דילמא", "למלאכה", "קאמר", "לה", "תיקו:"]) ∧
    (signals c silent = c ∧ signals c betrothal ≠ signals c work) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem domain (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context6bp1.drop 0).take 4 = ["לא", "אמר", "ולא", "כלום"] ∧
     (context6bp1.drop 4).take 12 = ["אמר", "לה", "לשפחתו", "הרי", "את", "מותרת", "לכל", "אדם", "לא", "אמר", "ולא", "כלום"] ∧
     (words.drop 28).take 8 = ["הרי", "את", "מותרת", "לכל", "אדם", "הרי", "היא", "מגורשת:"] ∧
     (words.drop 42).take 5 = ["לאשתו", "הרי", "את", "בת", "חורין"]) ∧
    (releases true d ≠ releases false d ∧ releases true false = false ∧ releases false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AmbiguityAndMismatchedReleaseFormulas
