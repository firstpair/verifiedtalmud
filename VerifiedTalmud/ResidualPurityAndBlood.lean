import VerifiedTalmud.Catalog
/-! 34b:2, 34b:5, 34b:8, 34b:10–12, 34b:13. Assume the exception concerning residual urine is rabbinic. An account limited to Torah law could not accommodate it, motivating the broader scope of the declaration of purity. Model the two proposed courses of deterioration only as alternatives within the discussion. After three days they yield opposite ritual classifications. The question remains open. Beit Shammai point to additional rules for a male with leprosy. This objection remains in the same subject even under a narrow test. Beit Hillel free the extra words for blood by narrowing the allowable objections. Beit Shammai allow a distinction from another impurity. Compare an inclusive reading of male with the other school’s general law of the zav. Each covers the minor. -/
namespace Talmud.ResidualPurityAndBlood
open Catalog

def paragraph2 : List String := ["וכי", "תימא", "ה\"נ", "טהור'", "מדאוריית'", "אבל", "טמאה", "מדרבנן", "אטו", "מי", "רגליה", "מדאורייתא", "מי", "מטמאו", "אלא", "ש\"מ", "טהורה", "אפילו", "מדרבנן", "ש\"מ"]
def paragraph5 : List String := ["ישראל", "דדייגי", "במצות", "חביל", "גופייהו", "ומסריח", "עובדי", "כוכבים", "דלא", "דייגי", "במצות", "לא", "חביל", "גופייהו", "ולא", "מסריח", "או", "דילמא", "כיון", "דאכלי", "שקצים", "ורמשים", "חביל", "גופייהו", "ומסריח", "תיקו"]
def paragraph8 : List String := ["וב\"ש", "נקבה", "מזכר", "לא", "אתיא", "דאיכא", "למיפרך", "מה", "לזכר", "שכן", "טעון", "פריעה", "ופרימה", "ואסור", "בתשמיש", "המטה", "תאמר", "בנקבה", "דלא"]
def paragraph10 : List String := ["אם", "אינו", "ענין", "לזכר", "תנהו", "ענין", "לנקבה", "ואם", "אינו", "ענין", "למעינותיה", "תנהו", "ענין", "לדמה", "לטמא", "דם", "טהרה", "שלה"]
def paragraph11 : List String := ["וב\"ש", "זכר", "מנקבה", "לא", "אתיא", "דאיכא", "למיפרך", "מה", "לנקבה", "שכן", "מטמאה", "מאונס", "תאמר", "בזכר", "דלא"]
def paragraph12 : List String := ["וב\"ה", "קיימי", "במצורע", "ופרכי", "מילי", "דזב", "וב\"ש", "שום", "טומאה", "פרכי"]
def paragraph13 : List String := ["ואיבעית", "אימא", "אמרי", "לך", "ב\"ש", "האי", "לזכר", "מיבעי", "ליה", "לזכר", "כל", "שהוא", "זכר", "(האי)", "בין", "גדול", "בין", "קטן", "ובית", "הלל", "נפקא", "להו", "מזאת", "תורת", "הזב", "בין", "גדול", "בין", "קטן"]

def words : List String := paragraph2 ++ paragraph5 ++ paragraph8 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def context34bp1 : List String := ["ואפי'", "במעי", "עובדת", "כוכבים", "ושל", "עובד", "כוכבים", "טהור'", "בכל", "מקום", "ואפי'", "במעי", "ישראלית", "חוץ", "ממי", "רגלים", "שבה"]
def context34bp4 : List String := ["בתוך", "ג'", "לא", "קמיבעיא", "ליה", "לרב", "פפא", "כי", "קמיבעיא", "ליה", "לאחר", "ג'", "מאי"]
def context34bp6 : List String := ["דם", "טהרה", "של", "מצורעת", "ב\"ש", "כו'", "מאי", "טעמא", "דב\"ה", "אמר", "ר'", "יצחק", "לזכר", "לרבות", "מצורע", "למעינותיו", "ולנקבה", "לרבות", "מצורעת", "למעינותיה"]
def context34bp9 : List String := ["וב\"ה", "לכתוב", "רחמנא", "בנקבה", "ולא", "בעי", "זכר", "ואנא", "אמינא", "ומה", "נקבה", "שאינה", "טעונה", "פריעה", "ופרימה", "ואינה", "אסורה", "בתשמיש", "המטה", "רבי", "רחמנא", "מעינותיה", "זכר", "לא", "כ\"ש"]
def exceptionWorks (rabbinic included : Bool) := !rabbinic || included
def retained (days : Nat) (deteriorates : Bool) := decide (days ≤ 3) || !deteriorates
def challenge (extraRule sameSubject strictScope : Bool) := extraRule && (sameSubject || !strictScope)
def includesYoung (direct general : Bool) := direct || general
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context34bp4.drop 7).take 4 = ["כי", "קמיבעיא", "ליה", "לאחר"]) else
  if p = «rabbi-yitzhak» then decide ((context34bp6.drop 9).take 3 = ["אמר", "ר'", "יצחק"]) else
  false

theorem urineException  :
    ((words.drop 8).take 6 = ["אטו", "מי", "רגליה", "מדאורייתא", "מי", "מטמאו"]) ∧
    (((context34bp1.drop 13).take 4 = ["חוץ", "ממי", "רגלים", "שבה"]) ∧ (exceptionWorks true false = false ∧ exceptionWorks true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem afterThree (n : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 36).take 6 = ["או", "דילמא", "כיון", "דאכלי", "שקצים", "ורמשים"] ∧
     (words.drop 45).take 1 = ["תיקו"]) ∧
    (3 < n → retained n true ≠ retained n false) := by
  refine ⟨by decide, ?_⟩
  simp [retained] <;> omega

theorem distinctRules  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 55).take 4 = ["שכן", "טעון", "פריעה", "ופרימה"]) ∧
    (challenge true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem reverseComparison  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 76).take 3 = ["תנהו", "ענין", "לדמה"] ∧
     (words.drop 92).take 3 = ["שכן", "מטמאה", "מאונס"] ∧
     (words.drop 105).take 3 = ["שום", "טומאה", "פרכי"]) ∧
    (((context34bp9.drop 22).take 3 = ["זכר", "לא", "כ\"ש"]) ∧ (challenge true false true = false ∧ challenge true false false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem age  :
    ((words.drop 122).take 4 = ["בין", "גדול", "בין", "קטן"]) ∧
    (includesYoung true false = includesYoung false true ∧ includesYoung true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResidualPurityAndBlood
