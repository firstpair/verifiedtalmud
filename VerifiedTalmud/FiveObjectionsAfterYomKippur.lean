import VerifiedTalmud.Catalog
/-! 26a:7. Use one answer per case. The first three involve purification. For the last two, Abaye points to a human participant who knows. These selected objections jointly cover the list even without the alternative replies. The two forms of Hoshaya’s title follow the aligned readings. Abaye cites knowledge of the participant. Rava gives the proceeding a fact-finding function. In the test for release by atonement alone, either reason independently defeats the proposed extension. -/
namespace Talmud.FiveObjectionsAfterYomKippur
open Catalog

def words : List String := ["אלא", "מעתה", "(סימן", "יולד\"ת", "מצור\"ע", "נזי\"ר", "סוט\"ה", "בעגל\"ה)"]
def context26ap8 : List String := ["ספק", "יולדת", "שעבר", "עליה", "יוה\"כ", "לא", "תייתי", "דהא", "כפר", "עליה", "יוה\"כ", "דחטא", "שאין", "מכיר", "בו", "אלא", "המקום", "הוא", "אמר", "רב", "הושעיא", "(ויקרא", "טז,", "טז)", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]
def context26ap11 : List String := ["אלא", "מעתה", "ספק", "מצורע", "שעבר", "יוה\"כ", "לא", "מייתי", "דהא", "עבר", "עליה", "יוה\"כ", "דחטא", "שאין", "מכיר", "בו", "אלא", "המקום", "הוא", "אמר", "ר'", "אושעיא", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]
def context26ap16 : List String := ["אמר", "אביי", "בועל", "מכיר", "בו", "רבא", "אמר", "סוטה", "כי", "מתייא", "לברר", "עון", "קא", "אתיא"]
def context26ap2 : List String := ["אלא", "מהא", "חטא", "שאין", "מכיר", "בו", "אלא", "המקום", "יוה\"כ", "מכפר", "ומינה", "חטא", "שאין", "מכיר", "בו", "אלא", "המקום", "הוא", "דיוה\"כ", "מכפר", "אבל", "דידע", "בה", "לא", "מכפר"]
def context26ap13 : List String := ["אלא", "מעתה", "ספק", "נזיר", "שעבר", "עליו", "יוה\"כ", "לא", "מייתי", "קרבן", "דהא", "כפר", "יוה\"כ", "דחטא", "שאין", "מכיר", "בו", "אלא", "המקום", "הוא", "אמר", "ר'", "אושעיא", "לכל", "חטאת", "ולא", "לכל", "טומאה"]
def context26ap15 : List String := ["אלא", "מעתה", "ספק", "סוטה", "שעבר", "עליה", "יוה\"כ", "לא", "תייתי", "דהא", "כפר", "עלה", "יוה\"כ", "דחטא", "שאינו", "מכיר", "בו", "אלא", "המקום", "אמר", "רבי", "הושעיא", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]
def context26ap17 : List String := ["אלא", "מעתה", "עגלה", "ערופה", "שעבר", "עליה", "יוה\"כ", "וכו'", "אמר", "אביי", "הורג", "מכיר", "רבא", "אמר", "אמר", "קרא", "(במדבר", "לה,", "לד)", "ולארץ", "לא", "יכופר", "לדם", "אשר", "שפך", "בה", "וגו"]


inductive Test where
  | birth | lesion | nazir | suspected | heifer
  deriving DecidableEq
open Test
def impurity : Test → Bool
  | birth | lesion | nazir => true
  | _ => false
def knows : Test → Bool
  | suspected | heifer => true
  | _ => false
def discharged (purification humanKnows clarifies : Bool) :=
  !(purification || humanKnows || clarifies)

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((context26ap8.drop 18).take 3 = ["אמר", "רב", "הושעיא"]) else
  if p = «rabbi-oshaya» then decide ((context26ap11.drop 19).take 3 = ["אמר", "ר'", "אושעיא"]) else
  if p = «abaye» then decide ((context26ap16.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context26ap16.drop 5).take 2 = ["רבא", "אמר"]) else
  false

theorem mnemonic (t : Test) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (context26ap2.drop 2).take 8 = ["חטא", "שאין", "מכיר", "בו", "אלא", "המקום", "יוה\"כ", "מכפר"] ∧
     (context26ap8.drop 24).take 5 = ["לכל", "חטאתם", "ולא", "לכל", "טומאתם"] ∧
     (context26ap13.drop 2).take 5 = ["ספק", "נזיר", "שעבר", "עליו", "יוה\"כ"] ∧
     (context26ap15.drop 2).take 5 = ["ספק", "סוטה", "שעבר", "עליה", "יוה\"כ"] ∧
     (context26ap17.drop 2).take 5 = ["עגלה", "ערופה", "שעבר", "עליה", "יוה\"כ"] ∧
     (context26ap17.drop 8).take 4 = ["אמר", "אביי", "הורג", "מכיר"] ∧
     (words.drop 3).take 5 = ["יולד\"ת", "מצור\"ע", "נזי\"ר", "סוט\"ה", "בעגל\"ה)"]) ∧
    ((impurity t ≠ knows t) ∧ discharged (impurity t) (knows t) false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem alternatives (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context26ap16.drop 10).take 4 = ["לברר", "עון", "קא", "אתיא"] ∧
     (words.drop 0).take 2 = ["אלא", "מעתה"]) ∧
    (discharged false true c = discharged false c true ∧ discharged false true c ≠ discharged false false false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FiveObjectionsAfterYomKippur
